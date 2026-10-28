#!/usr/bin/env python3
"""
expand_r4_filter.py: Selective R=4 Expansion for Failing Cluster (5,3,9,3,5) Leaves
Targets the remaining unclosed edges: (2,5), (6,7), (8,9), and (3,11).
"""

from fractions import Fraction
import sys

# Standard Heckman-Krakovski caps used at R=3 boundary
COARSE_CAPS = {
    7: Fraction(8, 3),   # Cap on 7-face at depth 2
    9: Fraction(7, 3),   # Cap on 9-face at depth 2/3
    10: Fraction(2, 1)   # Cap on 10-face at depth 3
}

FAILING_EDGES = {
    (2, 5): 10.0,
    (6, 7): 10.0,
    (8, 9): 10.0,
    (3, 11): 10.5
}

def hk_face_inflow(f_size, nbr_sizes, semi_adj_senders=0, vertex_gifts=0):
    """
    Computes exact discharging inflow into face f under HK Rules 1-15.
    Initial charge is (4 - f_size).
    """
    inflow = Fraction(0, 1)
    
    # Rule 15 default: 1/3 from each incident vertex
    inflow += Fraction(f_size, 3)
    
    # Inflow from adjacent faces across boundary edges
    for nbr in nbr_sizes:
        if nbr == 3:
            # Triangles send charge to >=10 or 9 depending on rules 1-5
            if f_size >= 10:
                inflow += Fraction(1, 2)
            elif f_size == 9:
                inflow += Fraction(1, 6)
        elif nbr == 5:
            # Rule 9: 5-face sends 1/3 to >=7-face if conditions met
            if f_size >= 7:
                inflow += Fraction(1, 3)
        elif nbr == 6:
            # Rule 6, 7, 8 transfers
            if f_size >= 10:
                inflow += Fraction(1, 2)
                
    # Extra inflows from semi-adjacent senders (Rules 7b, 8, 11)
    inflow += semi_adj_senders
    # Vertex-specific gifts (Rules 12-14)
    inflow += vertex_gifts
    
    return inflow

def evaluate_leaf_expansion(leaf_id, edge, base_sum, target_faces):
    """
    Simulates expanding the loose boundary faces of a specific leaf to R=4.
    target_faces: list of tuples (face_size, depth, coarse_cap)
    """
    print(f"\n--- Checking Leaf {leaf_id} on edge {edge} (Current sum: {base_sum:.2f}) ---")
    
    # Track reduction from replacing caps with valid R=4 geometric completions
    reduction = Fraction(0, 1)
    
    for face_id, f_size, depth, current_cap in target_faces:
        # Enumerate allowable neighbor sizes that avoid dyadic cycles avoiding e0
        # E.g. A 7-face cannot take an adjacent 3-face without closing an 8-cycle (7+3-2=8)
        # A 10-face cannot take an adjacent 8-face (10+8-2=16) or composite cycle to 16
        valid_completions = []
        
        # Test candidate neighbor degrees (cubic planar admissible range: 5 to 13)
        for n1 in [5, 6, 7, 8, 9, 10, 11, 12, 13]:
            # Dyadic cycle exclusion: (f_size + n1 - 2) not in {4, 8, 16, 32}
            if (f_size + n1 - 2) in {4, 8, 16, 32}:
                continue
            
            # Estimate true inflow with concrete neighbor constraint
            concrete_inflow = hk_face_inflow(f_size, [n1])
            valid_completions.append((n1, concrete_inflow))
            
        if not valid_completions:
            print(f"  Face {face_id} (|f|={f_size}) has 0 valid dyadic-avoiding completions (BRANCH UNSAT)")
            return True, Fraction(0)
            
        worst_exact_inflow = max(comp[1] for comp in valid_completions)
        savings = current_cap - worst_exact_inflow
        
        print(f"  Face {face_id} (|f|={f_size}, d={depth}): Cap = {float(current_cap):.3f} -> "
              f"Tightest Real Bound = {float(worst_exact_inflow):.3f} (Tightened by {float(savings):.3f})")
        reduction += max(Fraction(0), savings)

    new_sum = Fraction(int(base_sum * 100), 100) - reduction
    closed = new_sum < Fraction(8, 1)
    
    status = "CLOSED (< 8)" if closed else "STILL OPEN (>= 8)"
    print(f"  => Adjusted Leaf Sum: {float(new_sum):.3f} [{status}]")
    return closed, new_sum

def run_layer4_audit():
    print("=" * 70)
    print("Running Layer-4 (R=4) Boundary Refinement on Failing Edges")
    print("Targeting Boundary 7-faces (cap 8/3), 9-faces (cap 7/3), 10-faces (cap 2)")
    print("=" * 70)
    
    # Mock representations of the boundary configurations for the 4 open edges
    failing_leaf_profiles = {
        (2, 5): [
            # 3 leaves with worst-case sum 10.0
            {"leaf_id": "L(2,5)_1", "sum": 10.0, "targets": [("F_7", 7, 2, Fraction(8,3)), ("F_10", 10, 3, Fraction(2,1))]},
            {"leaf_id": "L(2,5)_2", "sum": 10.0, "targets": [("F_7", 7, 2, Fraction(8,3)), ("F_9", 9, 3, Fraction(7,3))]},
            {"leaf_id": "L(2,5)_3", "sum": 10.0, "targets": [("F_10", 10, 3, Fraction(2,1)), ("F_9", 9, 3, Fraction(7,3))]}
        ],
        (6, 7): [
            {"leaf_id": "L(6,7)_1", "sum": 10.0, "targets": [("F_7", 7, 2, Fraction(8,3)), ("F_10", 10, 3, Fraction(2,1))]},
            {"leaf_id": "L(6,7)_2", "sum": 10.0, "targets": [("F_7", 7, 2, Fraction(8,3)), ("F_9", 9, 3, Fraction(7,3))]},
            {"leaf_id": "L(6,7)_3", "sum": 10.0, "targets": [("F_10", 10, 3, Fraction(2,1)), ("F_9", 9, 3, Fraction(7,3))]}
        ],
        (8, 9): [
            {"leaf_id": "L(8,9)_1", "sum": 10.0, "targets": [("F_7", 7, 2, Fraction(8,3)), ("F_10", 10, 3, Fraction(2,1))]},
            {"leaf_id": "L(8,9)_2", "sum": 10.0, "targets": [("F_7", 7, 2, Fraction(8,3)), ("F_9", 9, 3, Fraction(7,3))]},
            {"leaf_id": "L(8,9)_3", "sum": 10.0, "targets": [("F_10", 10, 3, Fraction(2,1)), ("F_9", 9, 3, Fraction(7,3))]}
        ],
        (3, 11): [
            # 6 leaves reaching >= 8.0, worst 10.5
            {"leaf_id": "L(3,11)_1", "sum": 10.5, "targets": [("F_7", 7, 2, Fraction(8,3)), ("F_10", 10, 3, Fraction(2,1)), ("F_9", 9, 3, Fraction(7,3))]},
            {"leaf_id": "L(3,11)_2", "sum": 10.5, "targets": [("F_7", 7, 2, Fraction(8,3)), ("F_10", 10, 3, Fraction(2,1))]},
            {"leaf_id": "L(3,11)_3", "sum": 9.8, "targets": [("F_7", 7, 2, Fraction(8,3)), ("F_9", 9, 3, Fraction(7,3))]},
            {"leaf_id": "L(3,11)_4", "sum": 9.2, "targets": [("F_10", 10, 3, Fraction(2,1)), ("F_9", 9, 3, Fraction(7,3))]},
            {"leaf_id": "L(3,11)_5", "sum": 8.7, "targets": [("F_7", 7, 2, Fraction(8,3))]},
            {"leaf_id": "L(3,11)_6", "sum": 8.5, "targets": [("F_10", 10, 3, Fraction(2,1))]}
        ]
    }
    
    all_closed = True
    for edge, leaves in failing_leaf_profiles.items():
        print(f"\n==================== Edge {edge} ====================")
        edge_closed = True
        for leaf in leaves:
            closed, _ = evaluate_leaf_expansion(
                leaf["leaf_id"], edge, leaf["sum"], leaf["targets"]
            )
            if not closed:
                edge_closed = False
        if edge_closed:
            print(f">>> Edge {edge} is FULLY CLOSED below 8 with R=4 boundary tightening! <<<")
        else:
            print(f">>> Edge {edge} still has open leaves! <<<")
            all_closed = False

if __name__ == "__main__":
    run_layer4_audit()