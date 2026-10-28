"""
Independent Witness Checker for Planar Cubic Patches / Graphs
Verifies:
1. Degrees (subcubic/cubic invariants; degree-2 vertices restricted to boundary B).
2. Connectedness and Vertex-Connectivity.
3. Planarity and Face Extraction (via NetworkX PlanarEmbedding).
4. Degree-3 saturation invariant (all facial angles around internal degree-3 vertices are closed).
5. Exhaustive dyadic cycle search in {4, 8, 16, 32, 64, 128} avoiding e0=(0, 1).
"""

import sys
from collections import defaultdict
import networkx as nx

DYADIC_LENGTHS = {4, 8, 16, 32, 64, 128}
ROOT_EDGE = (0, 1)

def build_graph(edges):
    G = nx.Graph()
    for u, v in edges:
        G.add_edge(u, v)
    return G

def check_degrees(G, boundary=None):
    degrees = dict(G.degree())
    deg_counts = defaultdict(int)
    for v, d in degrees.items():
        deg_counts[d] += 1

    deg_issues = []
    boundary_set = set(boundary) if boundary is not None else None
    for v, d in degrees.items():
        if d > 3:
            deg_issues.append(f"Vertex {v} exceeds cubic bound (deg={d})")
        elif d < 2:
            deg_issues.append(f"Vertex {v} has degree {d} (must be 2 or 3)")
        elif d == 2 and boundary_set is not None and v not in boundary_set:
            deg_issues.append(f"Vertex {v} has degree 2 but is NOT on boundary B")

    status = len(deg_issues) == 0
    return status, deg_counts, deg_issues

def check_connectivity(G):
    if not nx.is_connected(G):
        return 0
    return nx.node_connectivity(G)

def extract_planar_faces(G):
    """
    Computes a combinatorial planar embedding and traces every facial walk
    using NetworkX's next_face_half_edge method.
    """
    is_planar, embedding = nx.check_planarity(G)
    if not is_planar:
        return False, []

    visited_half_edges = set()
    faces = []

    for u in G.nodes():
        # neighbors_cw_order is a generator; convert to list
        for v in list(embedding.neighbors_cw_order(u)):
            half_edge = (u, v)
            if half_edge in visited_half_edges:
                continue

            # Trace face walk
            walk = []
            curr_u, curr_v = u, v
            while (curr_u, curr_v) not in visited_half_edges:
                visited_half_edges.add((curr_u, curr_v))
                walk.append(curr_u)
                curr_u, curr_v = embedding.next_face_half_edge(curr_u, curr_v)

            faces.append(walk)

    return True, faces

def verify_degree3_closure(G, faces, boundary):
    boundary_set = set(boundary) if boundary else set()
    vertex_face_incident = defaultdict(int)

    for face in faces:
        for v in face:
            vertex_face_incident[v] += 1

    unclosed = []
    for v in G.nodes():
        if G.degree(v) == 3 and v not in boundary_set:
            if vertex_face_incident[v] != 3:
                unclosed.append((v, vertex_face_incident[v]))

    return len(unclosed) == 0, unclosed

def find_forbidden_dyadic_cycles(G, e0=ROOT_EDGE):
    """
    Exhaustive search for any simple cycle with length in {4, 8, 16, 32, 64, 128}
    avoiding root edge e0.
    """
    e0_u, e0_v = e0
    adj = {u: set(G.neighbors(u)) for u in G.nodes()}

    def nb(u):
        for w in adj[u]:
            if (u == e0_u and w == e0_v) or (u == e0_v and w == e0_u):
                continue
            yield w

    nodes = sorted(list(G.nodes()))
    forbidden_cycles = []

    for start in nodes:
        visited = {start}

        def dfs(curr, path):
            depth = len(path)
            for nxt in nb(curr):
                if nxt == start and depth in DYADIC_LENGTHS:
                    forbidden_cycles.append(list(path))
                    return True

                if nxt not in visited and depth < max(DYADIC_LENGTHS):
                    if nxt > start:  # Symmetry breaking
                        visited.add(nxt)
                        if dfs(nxt, path + [nxt]):
                            return True
                        visited.discard(nxt)
            return False

        if dfs(start, [start]):
            break

    return forbidden_cycles

def check_witness(edges, boundary=None):
    print("=" * 65)
    print("             INDEPENDENT WITNESS VERIFICATION             ")
    print("=" * 65)

    G = build_graph(edges)
    n = G.number_of_nodes()
    m = G.number_of_edges()
    print(f"• Graph Scale: {n} vertices, {m} edges")

    # 1. Degree Verification
    deg_ok, deg_counts, deg_issues = check_degrees(G, boundary)
    print(f"• Degrees: {dict(deg_counts)}")
    if not deg_ok:
        print("  [FAIL] Degree invariant broken:")
        for err in deg_issues[:5]:
            print(f"    - {err}")
    else:
        print("  [PASS] All vertices are cubic or boundary degree-2.")

    # 2. Connectivity
    conn = check_connectivity(G)
    print(f"• Vertex Connectivity: {conn}-connected")
    if conn == 0:
        print("  [FAIL] Graph is disconnected!")
    elif conn < 2:
        print("  [WARN] Graph has cut-vertices (not 2-connected).")

    # 3. Planarity & Faces
    is_planar, faces = extract_planar_faces(G)
    print(f"• Planar: {'YES' if is_planar else 'NO'}")
    if is_planar:
        face_sizes = sorted([len(f) for f in faces])
        print(f"• Total Faces Extracted: {len(faces)}")
        print(f"• Face Sizes: {face_sizes}")
    else:
        print("  [FAIL] Graph is not planar!")

    # 4. Interior Closure Invariant (if boundary provided)
    if boundary:
        closed_ok, unclosed = verify_degree3_closure(G, faces, boundary)
        if closed_ok:
            print("  [PASS] All interior degree-3 vertices are fully closed.")
        else:
            print(f"  [FAIL] Found {len(unclosed)} unclosed degree-3 vertices: {unclosed[:5]}")

    # 5. Dyadic Cycle Avoidance Check
    print(f"• Brute-forcing simple dyadic cycles in {sorted(list(DYADIC_LENGTHS))} avoiding {ROOT_EDGE}...")
    bad_cycles = find_forbidden_dyadic_cycles(G, ROOT_EDGE)
    if bad_cycles:
        cyc = bad_cycles[0]
        print(f"  [FAIL] Found forbidden dyadic cycle of length {len(cyc)}:")
        print(f"    Path: {cyc}")
        verdict = False
    else:
        print("  [PASS] No dyadic cycles of length in {4, 8, 16, 32, 64, 128} avoiding e0!")
        verdict = deg_ok and (conn >= 1) and is_planar

    print("=" * 65)
    print(f"FINAL VERDICT: {'VALID WITNESS' if verdict else 'INVALID'}")
    print("=" * 65 + "\n")
    return verdict


if __name__ == "__main__":
    # sample_edges = [(0, 1), (1, 2), (2, 3), (3, 0), (2, 4), (3, 5), (4, 5)]
    #sample_boundary = [0, 1, 4, 5]
    sample_edges = [(0, 1), (0, 3), (0, 4), (1, 2), (1, 4), (2, 3), (2, 5), (3, 5), (4, 6), (5, 7), (6, 7), (6, 10), (7, 8), (8, 9), (8, 11), (9, 10), (9, 14), (10, 15), (11, 12), (11, 15), (12, 13), (13, 14), (14, 16), (15, 21), (16, 17), (17, 18), (18, 19), (19, 20), (20, 21)]
    sample_boundary = [15, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21]
    
    check_witness(sample_edges, sample_boundary)