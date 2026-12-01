import OMAReductions.R_aist_latin_square_imbalance_1_mod_3_R1_H2_R1

-- Step aist-latin-square-imbalance-1-mod-3.R1.H2.R1.H1: hypothesis H1 of reduction aist-latin-square-imbalance-1-mod-3.R1.H2.R1
-- Credit: @jan23456789

/-!
For every order `n ≡ 1 (mod 3)` with `n ≤ 58` a near-perfect permutation `σ` of `Z_n` is given
explicitly: `σ` is a bijection onto `{0, …, n-1}` and `∑_x |σ(x) - σ(x+t)|` is `(n-1)(n+2)/3` or
`(n-1)(n+2)/3 + 2` for every shift `t ≠ 0`. Both facts are finite computations, checked by `decide`.
By symmetry only the shifts with `2t ≤ n` are computed (lemma `cyclic_half` of the reduction), which
turns each `σ` into a Latin square of imbalance `4n(n-1)/9`.
The permutations were found by simulated annealing.
-/

namespace OMA.LatinSmall

open OMA.S_aist_latin_square_imbalance_1_mod_3 OMA.R_aist_latin_square_imbalance_1_mod_3_R1_H2_R1

set_option maxRecDepth 100000 in
theorem c1 : ∃ L : Fin 1 → Fin 1 → Fin 1,
    IsLatin L ∧ imbalance L = (4 * (1 : ℕ) * ((1 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (by norm_num)
    ![0]
    (by decide) (by decide)

set_option maxRecDepth 100000 in
theorem c4 : ∃ L : Fin 4 → Fin 4 → Fin 4,
    IsLatin L ∧ imbalance L = (4 * (4 : ℕ) * ((4 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (by norm_num)
    ![0, 1, 3, 2]
    (by decide) (by decide)

set_option maxRecDepth 100000 in
theorem c7 : ∃ L : Fin 7 → Fin 7 → Fin 7,
    IsLatin L ∧ imbalance L = (4 * (7 : ℕ) * ((7 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (by norm_num)
    ![0, 1, 3, 4, 5, 2, 6]
    (by decide) (by decide)

set_option maxRecDepth 100000 in
theorem c10 : ∃ L : Fin 10 → Fin 10 → Fin 10,
    IsLatin L ∧ imbalance L = (4 * (10 : ℕ) * ((10 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (by norm_num)
    ![0, 1, 3, 7, 2, 8, 4, 5, 9, 6]
    (by decide) (by decide)

set_option maxRecDepth 100000 in
theorem c13 : ∃ L : Fin 13 → Fin 13 → Fin 13,
    IsLatin L ∧ imbalance L = (4 * (13 : ℕ) * ((13 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (by norm_num)
    ![2, 6, 8, 4, 7, 0, 5, 11, 10, 9, 1, 12, 3]
    (by decide) (by decide)

set_option maxRecDepth 100000 in
theorem c16 : ∃ L : Fin 16 → Fin 16 → Fin 16,
    IsLatin L ∧ imbalance L = (4 * (16 : ℕ) * ((16 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (by norm_num)
    ![2, 9, 1, 6, 5, 10, 7, 11, 0, 4, 8, 14, 15, 3, 13, 12]
    (by decide) (by decide)

set_option maxRecDepth 100000 in
theorem c19 : ∃ L : Fin 19 → Fin 19 → Fin 19,
    IsLatin L ∧ imbalance L = (4 * (19 : ℕ) * ((19 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (by norm_num)
    ![16, 3, 18, 6, 12, 17, 10, 0, 11, 14, 5, 4, 1, 2, 8, 13, 15, 9, 7]
    (by decide) (by decide)

set_option maxRecDepth 100000 in
theorem c22 : ∃ L : Fin 22 → Fin 22 → Fin 22,
    IsLatin L ∧ imbalance L = (4 * (22 : ℕ) * ((22 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (by norm_num)
    ![16, 15, 5, 13, 4, 0, 8, 6, 17, 14, 12, 2, 3, 11, 20, 1, 21, 7, 18, 19, 10, 9]
    (by decide) (by decide)

set_option maxRecDepth 100000 in
theorem c25 : ∃ L : Fin 25 → Fin 25 → Fin 25,
    IsLatin L ∧ imbalance L = (4 * (25 : ℕ) * ((25 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (by norm_num)
    ![8, 0, 9, 18, 3, 15, 4, 20, 14, 21, 22, 17, 6, 11, 13, 16, 10, 7, 19, 1, 5, 12, 2, 24, 23]
    (by decide) (by decide)

set_option maxRecDepth 100000 in
theorem c28 : ∃ L : Fin 28 → Fin 28 → Fin 28,
    IsLatin L ∧ imbalance L = (4 * (28 : ℕ) * ((28 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (by norm_num)
    ![10, 5, 8, 20, 19, 9, 21, 13, 16, 23, 18, 25, 6, 4, 22, 26, 12, 1, 11, 14, 2, 24, 3, 27, 17, 15, 0, 7]
    (by decide) (by decide)

set_option maxRecDepth 100000 in
theorem c31 : ∃ L : Fin 31 → Fin 31 → Fin 31,
    IsLatin L ∧ imbalance L = (4 * (31 : ℕ) * ((31 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (by norm_num)
    ![16, 7, 28, 1, 25, 29, 2, 26, 22, 4, 11, 9, 19, 23, 21, 6, 5, 0, 12, 3, 20, 18, 14, 10, 30, 24, 17, 13, 15, 27, 8]
    (by decide) (by decide)

set_option maxRecDepth 100000 in
theorem c34 : ∃ L : Fin 34 → Fin 34 → Fin 34,
    IsLatin L ∧ imbalance L = (4 * (34 : ℕ) * ((34 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (by norm_num)
    ![17, 33, 22, 9, 19, 30, 28, 25, 6, 2, 31, 27, 8, 23, 7, 18, 5, 14, 21, 10, 15, 13, 1, 12, 0, 32, 16, 26, 29, 24, 3, 11, 20, 4]
    (by decide) (by decide)

set_option maxRecDepth 100000 in
theorem c37 : ∃ L : Fin 37 → Fin 37 → Fin 37,
    IsLatin L ∧ imbalance L = (4 * (37 : ℕ) * ((37 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (by norm_num)
    ![7, 36, 27, 13, 8, 19, 20, 29, 17, 2, 14, 15, 28, 6, 21, 23, 3, 33, 10, 24, 30, 32, 1, 34, 22, 12, 18, 26, 25, 31, 11, 35, 16, 4, 9, 5, 0]
    (by decide) (by decide)

set_option maxRecDepth 100000 in
theorem c40 : ∃ L : Fin 40 → Fin 40 → Fin 40,
    IsLatin L ∧ imbalance L = (4 * (40 : ℕ) * ((40 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (by norm_num)
    ![9, 36, 38, 4, 24, 18, 0, 25, 5, 34, 30, 31, 15, 39, 37, 8, 14, 28, 16, 10, 27, 21, 35, 1, 3, 2, 12, 29, 23, 6, 11, 19, 13, 20, 7, 32, 17, 33, 22, 26]
    (by decide) (by decide)

set_option maxRecDepth 100000 in
theorem c43 : ∃ L : Fin 43 → Fin 43 → Fin 43,
    IsLatin L ∧ imbalance L = (4 * (43 : ℕ) * ((43 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (by norm_num)
    ![36, 1, 15, 14, 34, 11, 5, 10, 35, 21, 8, 23, 24, 25, 3, 4, 39, 2, 32, 17, 16, 37, 22, 27, 41, 29, 33, 30, 26, 7, 40, 13, 9, 20, 28, 18, 31, 6, 0, 12, 38, 42, 19]
    (by decide) (by decide)

set_option maxRecDepth 100000 in
theorem c46 : ∃ L : Fin 46 → Fin 46 → Fin 46,
    IsLatin L ∧ imbalance L = (4 * (46 : ℕ) * ((46 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (by norm_num)
    ![12, 38, 29, 41, 26, 16, 32, 43, 30, 45, 21, 34, 6, 9, 5, 25, 2, 17, 14, 19, 33, 1, 42, 36, 4, 7, 35, 8, 11, 22, 37, 40, 24, 13, 0, 18, 27, 44, 10, 15, 39, 23, 28, 20, 3, 31]
    (by decide) (by decide)

set_option maxRecDepth 100000 in
theorem c49 : ∃ L : Fin 49 → Fin 49 → Fin 49,
    IsLatin L ∧ imbalance L = (4 * (49 : ℕ) * ((49 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (by norm_num)
    ![7, 41, 48, 31, 21, 15, 39, 23, 14, 36, 38, 44, 28, 16, 40, 8, 22, 32, 33, 25, 29, 12, 19, 3, 24, 5, 47, 13, 46, 4, 2, 42, 37, 30, 17, 26, 6, 43, 45, 0, 9, 1, 20, 11, 27, 18, 10, 34, 35]
    (by decide) (by decide)

set_option maxRecDepth 100000 in
theorem c52 : ∃ L : Fin 52 → Fin 52 → Fin 52,
    IsLatin L ∧ imbalance L = (4 * (52 : ℕ) * ((52 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (by norm_num)
    ![18, 42, 10, 36, 27, 16, 17, 50, 13, 2, 34, 32, 35, 37, 28, 39, 6, 19, 51, 26, 1, 45, 24, 49, 30, 48, 9, 31, 5, 20, 47, 40, 21, 12, 25, 22, 11, 43, 38, 44, 41, 7, 33, 29, 46, 4, 8, 14, 23, 15, 0, 3]
    (by decide) (by decide)

set_option maxRecDepth 100000 in
theorem c55 : ∃ L : Fin 55 → Fin 55 → Fin 55,
    IsLatin L ∧ imbalance L = (4 * (55 : ℕ) * ((55 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (by norm_num)
    ![46, 6, 22, 9, 12, 37, 7, 31, 23, 21, 17, 54, 43, 47, 3, 52, 53, 28, 44, 29, 15, 41, 45, 4, 19, 36, 38, 50, 20, 33, 25, 10, 32, 2, 39, 24, 42, 8, 13, 14, 27, 11, 51, 40, 16, 0, 1, 18, 49, 5, 30, 48, 26, 35, 34]
    (by decide) (by decide)

set_option maxRecDepth 100000 in
theorem c58 : ∃ L : Fin 58 → Fin 58 → Fin 58,
    IsLatin L ∧ imbalance L = (4 * (58 : ℕ) * ((58 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (by norm_num)
    ![33, 52, 51, 57, 46, 56, 20, 17, 11, 53, 37, 13, 41, 38, 21, 6, 34, 2, 5, 23, 10, 45, 18, 43, 19, 15, 24, 49, 16, 9, 48, 0, 32, 47, 26, 50, 12, 1, 29, 36, 40, 3, 27, 30, 31, 54, 55, 8, 42, 14, 35, 22, 7, 28, 39, 44, 4, 25]
    (by decide) (by decide)

end OMA.LatinSmall

theorem OMA.solution : OMA.R_aist_latin_square_imbalance_1_mod_3_R1_H2_R1.H1 := by
  intro n hn hle
  have h : n = 1 ∨ n = 4 ∨ n = 7 ∨ n = 10 ∨ n = 13 ∨ n = 16 ∨ n = 19 ∨ n = 22 ∨ n = 25 ∨ n = 28 ∨ n = 31 ∨ n = 34 ∨ n = 37 ∨ n = 40 ∨ n = 43 ∨ n = 46 ∨ n = 49 ∨ n = 52 ∨ n = 55 ∨ n = 58 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.LatinSmall.c1
  · exact OMA.LatinSmall.c4
  · exact OMA.LatinSmall.c7
  · exact OMA.LatinSmall.c10
  · exact OMA.LatinSmall.c13
  · exact OMA.LatinSmall.c16
  · exact OMA.LatinSmall.c19
  · exact OMA.LatinSmall.c22
  · exact OMA.LatinSmall.c25
  · exact OMA.LatinSmall.c28
  · exact OMA.LatinSmall.c31
  · exact OMA.LatinSmall.c34
  · exact OMA.LatinSmall.c37
  · exact OMA.LatinSmall.c40
  · exact OMA.LatinSmall.c43
  · exact OMA.LatinSmall.c46
  · exact OMA.LatinSmall.c49
  · exact OMA.LatinSmall.c52
  · exact OMA.LatinSmall.c55
  · exact OMA.LatinSmall.c58
