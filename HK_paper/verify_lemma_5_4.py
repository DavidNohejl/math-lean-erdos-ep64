#!/usr/bin/env python3
"""
Exact verification of Heckman-Krakovski Lemma 5.4 (items 1-36)
directly from Discharging Rules (1)-(15) and Lemma 5.4a.
"""
from fractions import Fraction


def vertex_charge_to_f(s1, s2, f_size, five_has_two_3=False, all_nbrs_touch_3=False):
    """Rules (12)-(15): charge sent to f by a vertex incident to (f, s1, s2)."""
    a, b = sorted((s1, s2))
    if a == 3:
        if b >= 9:
            return Fraction(1, 2)  # Rule 12
        if b == 6:
            return Fraction(2, 3)  # Rule 13
        if b == 5:
            return Fraction(2, 3) if (five_has_two_3 and all_nbrs_touch_3) else Fraction(1, 1)  # Rule 14
    return Fraction(1, 3)  # Rule 15


def tri_charge_to_f(f_size, s1, s2, five_two_3=False, other_3_touches_f=False, other_3_touches_9=False):
    """Rules (1)-(7): charge sent to f by an adjacent 3-face with other neighbors (s1, s2)."""
    a, b = sorted((s1, s2))
    if a >= 10 and b >= 10:
        n10 = sum(x == 10 for x in (f_size, a, b))
        if f_size >= 11:
            return Fraction(2, 5) if n10 == 1 else Fraction(1, 3)  # Rules 1, 2
        if f_size == 10:
            return Fraction(1, 5) if n10 == 1 else Fraction(1, 3)  # Rules 1, 2
        return Fraction(0, 1)  # Rule 3 (f_size == 9)
    if a == 9 and b >= 11:
        return Fraction(1, 2) if f_size >= 11 else Fraction(0, 1)  # Rule 3
    if a == 5:
        if f_size == 9:
            return Fraction(0, 1) if (five_two_3 and other_3_touches_f) else Fraction(1, 6)  # Rule 5
        if b == 9:
            return Fraction(1, 1) if (five_two_3 and other_3_touches_9) else Fraction(5, 6)  # Rule 5
        # (5, >=10, >=10)
        if not five_two_3:
            return Fraction(1, 2)  # Rule 4a
        return Fraction(1, 6) if other_3_touches_f else Fraction(5, 6)  # Rule 4b
    if a == 6 and b == 6:
        return Fraction(4, 3) if f_size >= 10 else Fraction(2, 3)  # Rule 7a, 7b(i)
    if a == 6 and b >= 9:
        if f_size == 9:
            return Fraction(1, 6)  # Rule 6a
        return Fraction(5, 6) if b == 9 else Fraction(1, 2)  # Rule 6a, 6b
    raise ValueError(f"Unhandled 3-face neighbors: {(f_size, a, b)}")


def eval_cluster(chain, f_size, ext_left=11, ext_right=11, ears=(), bridge=None):
    """
    chain: list of face sizes along P(c), e.g. [9, 3, 5]
    ears:  indices i in chain where chain[i]==5 has a 5^3 ear (3-face off f)
    bridge: None, '3_6' (Rule 8), '3_9' (Rule 7b.ii), '5_6' (Rule 11), or '5_10' (Rule 10 on chain 5)
    """
    n = len(chain)
    ear_set = set(ears)
    total = Fraction(0, 1)

    # Helper: does chain[i] (a 5-face) have 2 adjacent 3-faces?
    def five_two_3(i):
        cnt = (i in ear_set) + (i > 0 and chain[i - 1] == 3) + (i + 1 < n and chain[i + 1] == 3)
        return cnt >= 2

    # 1. Vertex charges along P(c): n+1 vertices
    for k in range(n + 1):
        left = ext_left if k == 0 else chain[k - 1]
        right = ext_right if k == n else chain[k]
        two3 = all3 = False
        if (left == 3 and right == 5) or (left == 5 and right == 3):
            fi = k if right == 5 else k - 1
            two3 = five_two_3(fi)
            # In a (3,5,3) chain, both neighbors of v on f touch a 3-face; with a 5^3 ear, the outer vertex does not.
            all3 = (fi > 0 and chain[fi - 1] == 3) and (fi + 1 < n and chain[fi + 1] == 3)
        total += vertex_charge_to_f(left, right, f_size, two3, all3)

    # 2. Adjacent face charges along P(c)
    for i, s in enumerate(chain):
        left = ext_left if i == 0 else chain[i - 1]
        right = ext_right if i == n - 1 else chain[i + 1]
        if s == 3:
            two3 = o_f = o_9 = False
            if left == 5 or right == 5:
                fi = i - 1 if left == 5 else i + 1
                two3 = five_two_3(fi)
                if two3:
                    if fi in ear_set:
                        # Ear is disjoint from f; it touches a 9-face iff the 3-face is between 9 and 5^3
                        o_f = False
                        o_9 = (left == 9 or right == 9)
                    else:
                        # Other 3-face is on f
                        o_f = True
                        o_9 = False
            total += tri_charge_to_f(f_size, left, right, two3, o_f, o_9)
        elif s == 5:
            has3 = (i in ear_set) or (left == 3) or (right == 3)
            if not has3:
                total += Fraction(2, 3) if bridge == "5_10" else Fraction(1, 3)  # Rules 10, 9

    # 3. Semi-adjacent bridge charges
    if bridge == "3_6":
        total += Fraction(1, 1)      # Rule 8
    elif bridge == "3_9":
        total += Fraction(2, 3)      # Rule 7b(ii)
    elif bridge == "5_6":
        total += Fraction(1, 6)      # Rule 11

    return total, total / (n + 1)


# (label, kwargs, expected ch_f, expected fr_f)
CASES = [
    ("1a: (3) |f|=9",                dict(chain=[3], f_size=9,  ext_left=11, ext_right=11), Fraction(1, 1),   Fraction(1, 2)),
    ("1b.i: (3) |f|>=11, 9-nbr",     dict(chain=[3], f_size=11, ext_left=9,  ext_right=11), Fraction(3, 2),   Fraction(3, 4)),
    ("1b.ii: (3) |f|>=11, one 10",   dict(chain=[3], f_size=11, ext_left=10, ext_right=11), Fraction(7, 5),   Fraction(7, 10)),
    ("1b.iii: (3) |f|>=11, two 10s", dict(chain=[3], f_size=11, ext_left=10, ext_right=10), Fraction(4, 3),   Fraction(2, 3)),
    ("1c: (3) |f|=10, no 10-nbr",    dict(chain=[3], f_size=10, ext_left=11, ext_right=11), Fraction(6, 5),   Fraction(3, 5)),
    ("1c: (3) |f|=10, >=1 10-nbr",   dict(chain=[3], f_size=10, ext_left=10, ext_right=11), Fraction(4, 3),   Fraction(2, 3)),
    ("2: (5)",                       dict(chain=[5], f_size=11),                            Fraction(1, 1),   Fraction(1, 2)),
    ("3a: (3,5) |f|=9",              dict(chain=[3,5], f_size=9),                           Fraction(2, 1),   Fraction(2, 3)),
    ("3b: (3,5) |f|>=10, no 9",      dict(chain=[3,5], f_size=11, ext_left=10),             Fraction(7, 3),   Fraction(7, 9)),
    ("3b: (3,5) |f|>=11, 9-nbr",     dict(chain=[3,5], f_size=11, ext_left=9),              Fraction(8, 3),   Fraction(8, 9)),
    ("4a: (3,5,3) |f|=9",            dict(chain=[3,5,3], f_size=9),                         Fraction(7, 3),   Fraction(7, 12)),
    ("4b: (3,5,3) |f|>=10",          dict(chain=[3,5,3], f_size=11),                        Fraction(8, 3),   Fraction(2, 3)),
    ("5a: (3,5^3) |f|=9",            dict(chain=[3,5], f_size=9,  ears=(1,)),               Fraction(2, 1),   Fraction(2, 3)),
    ("5b: (3,5^3) |f|>=10",          dict(chain=[3,5], f_size=11, ears=(1,)),               Fraction(8, 3),   Fraction(8, 9)),
    ("6a: (3,6) |f|=9",              dict(chain=[3,6], f_size=9),                           Fraction(5, 3),   Fraction(5, 9)),
    ("6b: (3,6) |f|>=10",            dict(chain=[3,6], f_size=11),                          Fraction(2, 1),   Fraction(2, 3)),
    ("7a: (3,6,5) |f|=9",            dict(chain=[3,6,5], f_size=9),                         Fraction(7, 3),   Fraction(7, 12)),
    ("7b: (3,6,5) |f|>=10",          dict(chain=[3,6,5], f_size=11),                        Fraction(8, 3),   Fraction(2, 3)),
    ("8a: (6,3,6) |f|=9",            dict(chain=[6,3,6], f_size=9),                         Fraction(8, 3),   Fraction(2, 3)),
    ("8b: (6,3,6) |f|>=10",          dict(chain=[6,3,6], f_size=11),                        Fraction(10, 3),  Fraction(5, 6)),
    ("9: (6,3,6,5)",                 dict(chain=[6,3,6,5], f_size=11),                      Fraction(4, 1),   Fraction(4, 5)),
    ("10a: (3,5,6,3) |f|=9",         dict(chain=[3,5,6,3], f_size=9),                       Fraction(10, 3),  Fraction(2, 3)),
    ("10b: (3,5,6,3) |f|>=10",       dict(chain=[3,5,6,3], f_size=11),                      Fraction(4, 1),   Fraction(4, 5)),
    ("11: (6,3,6,6,3)",              dict(chain=[6,3,6,6,3], f_size=11),                    Fraction(5, 1),   Fraction(5, 6)),
    ("12: (3,6,6,3,6,6,3)",          dict(chain=[3,6,6,3,6,6,3], f_size=11),                Fraction(20, 3),  Fraction(5, 6)),
    ("13a: (3,6,6,3) |f|=9",         dict(chain=[3,6,6,3], f_size=9),                       Fraction(3, 1),   Fraction(3, 5)),
    ("13b: (3,6,6,3) |f|>=10",       dict(chain=[3,6,6,3], f_size=11),                      Fraction(11, 3),  Fraction(11, 15)),
    ("14: (6,3,6,5,3)",              dict(chain=[6,3,6,5,3], f_size=11),                    Fraction(16, 3),  Fraction(8, 9)),
    ("15: (6^_3_6)",                 dict(chain=[6,6], f_size=11, bridge="3_6"),            Fraction(2, 1),   Fraction(2, 3)),
    ("16: (6^_9_6)",                 dict(chain=[6,6], f_size=11, bridge="3_9"),            Fraction(5, 3),   Fraction(5, 9)),
    ("17: (6^_3_6,5)",               dict(chain=[6,6,5], f_size=11, bridge="3_6"),          Fraction(8, 3),   Fraction(2, 3)),
    ("18: (6^_3_6,5,3)",             dict(chain=[6,6,5,3], f_size=11, bridge="3_6"),        Fraction(4, 1),   Fraction(4, 5)),
    ("19: (6^_3_6,6,3)",             dict(chain=[6,6,6,3], f_size=11, bridge="3_6"),        Fraction(11, 3),  Fraction(11, 15)),
    ("20: (6^{656}6)",               dict(chain=[6,6], f_size=11, bridge="5_6"),            Fraction(7, 6),   Fraction(7, 18)),
    ("21: (6^6 5^6 6)",              dict(chain=[6,5,6], f_size=11, bridge="5_10"),         Fraction(2, 1),   Fraction(1, 2)),
    ("22: (9,3,5,3)",                dict(chain=[9,3,5,3], f_size=11),                      Fraction(11, 3),  Fraction(11, 15)),
    ("23: (3,9,3,5,3)",              dict(chain=[3,9,3,5,3], f_size=11),                    Fraction(29, 6),  Fraction(29, 36)),
    ("24: (3,9,3,5)",                dict(chain=[3,9,3,5], f_size=11),                      Fraction(25, 6),  Fraction(5, 6)),
    ("25: (5,3,9,3,5)",              dict(chain=[5,3,9,3,5], f_size=11),                    Fraction(16, 3),  Fraction(8, 9)),
    ("26: (9,3,5^3)",                dict(chain=[9,3,5], f_size=11, ears=(2,)),             Fraction(19, 6),  Fraction(19, 24)),
    ("27: (3,9,3,5^3)",              dict(chain=[3,9,3,5], f_size=11, ears=(3,)),           Fraction(13, 3),  Fraction(13, 15)),
    ("28: (5,9,3,5^3)",              dict(chain=[5,9,3,5], f_size=11, ears=(3,)),           Fraction(23, 6),  Fraction(23, 30)),
    ("29: (5,3,9,3,5^3)",            dict(chain=[5,3,9,3,5], f_size=11, ears=(4,)),         Fraction(11, 2),  Fraction(11, 12)),
    ("30: (5^3,3,9,3,5^3)",          dict(chain=[5,3,9,3,5], f_size=11, ears=(0, 4)),       Fraction(17, 3),  Fraction(17, 18)),
    ("31: (9,5^3,3)",                dict(chain=[9,5,3], f_size=11, ears=(1,)),             Fraction(3, 1),   Fraction(3, 4)),
    ("32: (3,9,5^3,3)",              dict(chain=[3,9,5,3], f_size=11, ears=(2,)),           Fraction(25, 6),  Fraction(5, 6)),
    ("33: (9,3,6)",                  dict(chain=[9,3,6], f_size=11),                        Fraction(8, 3),   Fraction(2, 3)),
    ("34: (3,9,3,6)",                dict(chain=[3,9,3,6], f_size=11),                      Fraction(23, 6),  Fraction(23, 30)),
    ("35: (3,6,5,6,3)",              dict(chain=[3,6,5,6,3], f_size=11),                    Fraction(13, 3),  Fraction(13, 18)),
    ("36: (5^3,3,9,5,9,3,5^3)",      dict(chain=[5,3,9,5,9,3,5], f_size=11, ears=(0, 6)),   Fraction(20, 3),  Fraction(5, 6)),
]

if __name__ == "__main__":
    for label, kw, exp_ch, exp_fr in CASES:
        ch, fr = eval_cluster(**kw)
        assert ch == exp_ch and fr == exp_fr, f"FAIL {label}: got ({ch}, {fr}), expected ({exp_ch}, {exp_fr})"
    print(f"ALL {len(CASES)} Lemma 5.4 cases verified exactly.")