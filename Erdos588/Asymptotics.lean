module

public import Erdos588.Construction
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Asymptotic Proofs for Erdős Problem #588 Variants

Proves all four `research solved` lower-bound theorems from `FormalConjectures/ErdosProblems/588.lean`:
1. `erdos_588.variants.solymosi_stojakovic`
2. `erdos_588.variants.grunbaum`
3. `erdos_588.variants.karteszi`
4. `erdos_588.variants.grunbaum_order`
-/

@[expose] public section

open Filter Asymptotics EuclideanGeometry

namespace Erdos588

/-- Solymosi–Stojaković (2013): for all `k ≥ 4`,
`f_k(n) ≥ c * n^(2 - C / √(log n))` for all sufficiently large `n`. -/
theorem erdos_588.variants.solymosi_stojakovic :
    ∀ k : ℕ, 4 ≤ k → ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ) ^ (2 - C / Real.sqrt (Real.log (n : ℝ))) ≤
        (numLinesWithPointsMax k n : ℝ) := by
  intro k hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk2_gt1 : (1 : ℝ) < 2 * (k : ℝ) := by
    have : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hlog2k_pos : 0 < Real.log (2 * (k : ℝ)) := Real.log_pos hk2_gt1
  let c : ℝ := 1 / (4 * (k : ℝ) ^ 2)
  let C : ℝ := 16 + 2 * Real.log (2 * (k : ℝ))
  have hc_pos : 0 < c := by positivity
  have hC_pos : 0 < C := by positivity
  refine ⟨c, hc_pos, C, hC_pos, ?_⟩

  -- Choose threshold L0 = max 4 (2 * C)
  let L0 : ℝ := max 4 (2 * C)
  have hL0_ge4 : 4 ≤ L0 := le_max_left _ _
  have hL0_ge2C : 2 * C ≤ L0 := le_max_right _ _
  have hev : ∀ᶠ n : ℕ in atTop, L0 ≤ Real.sqrt (Real.log (n : ℝ)) := by
    have hlog_inf : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hsqrt_inf : Tendsto (fun n : ℕ => Real.sqrt (Real.log (n : ℝ))) atTop atTop :=
      (Filter.tendsto_atTop.mpr (fun b => by
        filter_upwards [Filter.eventually_ge_atTop (max b 0 ^ 2)] with x hx
        have hb : max b 0 ≤ Real.sqrt x := by
          rw [← Real.sqrt_sq (le_max_right b 0)]
          exact Real.sqrt_le_sqrt hx
        exact (le_max_left b 0).trans hb)).comp hlog_inf
    exact hsqrt_inf.eventually_ge_atTop L0

  filter_upwards [hev] with n hnL0
  set L : ℝ := Real.sqrt (Real.log (n : ℝ))
  have hL4 : 4 ≤ L := hL0_ge4.trans hnL0
  have hL2C : 2 * C ≤ L := hL0_ge2C.trans hnL0
  have hL_pos : 0 < L := by linarith
  have hlogn_pos : 0 < Real.log (n : ℝ) := by
    by_contra hle
    push Not at hle
    have : L = 0 := Real.sqrt_eq_zero_of_nonpos hle
    linarith
  have hlogn_eq : Real.log (n : ℝ) = L ^ 2 := (Real.sq_sqrt (le_of_lt hlogn_pos)).symm
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    by_contra hle
    push Not at hle
    have h0 : (n : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg n)
    rw [h0, Real.log_zero] at hlogn_pos
    linarith
  have hn_eq_exp : (n : ℝ) = Real.exp (L ^ 2) := by
    rw [← hlogn_eq, Real.exp_log hn_pos]

  -- Parameters d = ⌊L⌋ and m = ⌊exp((log n - log k) / d)⌋
  let d : ℕ := Nat.floor L
  have hd_le : (d : ℝ) ≤ L := Nat.floor_le (le_of_lt hL_pos)
  have hd_gt : L - 1 < (d : ℝ) := Nat.lt_floor_add_one L |> fun h => by linarith
  have hd_half : L / 2 ≤ (d : ℝ) := by linarith
  have hd1 : 1 ≤ d := by
    have : (1 : ℝ) ≤ (d : ℝ) := by linarith
    exact_mod_cast this
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity

  have hlogk_le : Real.log (k : ℝ) ≤ Real.log (2 * (k : ℝ)) := by
    apply Real.log_le_log hk_pos; linarith
  have hlogk_lt_L : Real.log (k : ℝ) ≤ L / 4 := by
    have : 2 * Real.log (2 * (k : ℝ)) ≤ C := by dsimp [C]; linarith
    linarith
  have hdiff_ge : (7 / 8 : ℝ) * L ^ 2 ≤ Real.log (n : ℝ) - Real.log (k : ℝ) := by
    rw [hlogn_eq]
    nlinarith
  let M : ℝ := Real.exp ((Real.log (n : ℝ) - Real.log (k : ℝ)) / (d : ℝ))
  have hM_ge4 : 4 ≤ M := by
    have hexp_arg : (2 : ℝ) ≤ (Real.log (n : ℝ) - Real.log (k : ℝ)) / (d : ℝ) := by
      rw [le_div_iff₀ hd_pos]
      nlinarith
    have h2 : (4 : ℝ) ≤ Real.exp 2 := by
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ); linarith
      calc (4 : ℝ) = 2 * 2 := by norm_num
        _ ≤ Real.exp 1 * Real.exp 1 := mul_le_mul he1 he1 (by norm_num) (le_of_lt (Real.exp_pos 1))
        _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num
    exact h2.trans (Real.exp_le_exp.mpr hexp_arg)
  have hM_pos : 0 < M := by linarith

  let m : ℕ := Nat.floor M
  have hm_le : (m : ℝ) ≤ M := Nat.floor_le (le_of_lt hM_pos)
  have hm_gt : M - 1 < (m : ℝ) := Nat.lt_floor_add_one M |> fun h => by linarith
  have hm_half : M / 2 ≤ (m : ℝ) := by linarith
  have hm2 : 2 ≤ m := by
    have : (2 : ℝ) ≤ (m : ℝ) := by linarith
    exact_mod_cast this
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity

  -- Verify k * m^d ≤ n
  have hMd_eq : M ^ d = (n : ℝ) / (k : ℝ) := by
    dsimp [M]
    rw [← Real.exp_nat_mul, mul_div_cancel₀ _ (ne_of_gt hd_pos), Real.exp_sub,
      Real.exp_log hn_pos, Real.exp_log hk_pos]
  have hkm_le_n : k * m ^ d ≤ n := by
    have hreal : ((k * m ^ d : ℕ) : ℝ) ≤ (n : ℝ) := by
      push_cast
      calc (k : ℝ) * (m : ℝ) ^ d
          ≤ (k : ℝ) * M ^ d := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_of_lt hm_pos) hm_le d) (le_of_lt hk_pos)
        _ = (k : ℝ) * ((n : ℝ) / (k : ℝ)) := by rw [hMd_eq]
        _ = (n : ℝ) := mul_div_cancel₀ _ (ne_of_gt hk_pos)
    exact_mod_cast hreal

  -- Apply the master combinatorial grid bound
  obtain ⟨A_card, hA1_nat, hA2_nat⟩ := numLinesWithPointsMax_lower_grid hk hd1 hm2 hkm_le_n

  -- Upper bounds on m, d, (2*(k-1))^d in terms of exp(const * L)
  have hm_ub : (m : ℝ) ≤ Real.exp (2 * L) := by
    have harg : (Real.log (n : ℝ) - Real.log (k : ℝ)) / (d : ℝ) ≤ 2 * L := by
      rw [div_le_iff₀ hd_pos, hlogn_eq]
      have hlogk_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by
        have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
        exact this)
      nlinarith
    exact hm_le.trans (Real.exp_le_exp.mpr harg)
  have hd_ub : (d : ℝ) ≤ Real.exp L :=
    hd_le.trans (by linarith [Real.add_one_le_exp L])
  have h2s_ub : (2 * ((k - 1 : ℕ) : ℝ)) ^ d ≤ Real.exp (L * Real.log (2 * (k : ℝ))) := by
    have h1 : 2 * ((k - 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
      have : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
      linarith
    have hnn : 0 ≤ 2 * ((k - 1 : ℕ) : ℝ) := by positivity
    calc (2 * ((k - 1 : ℕ) : ℝ)) ^ d
        ≤ (2 * (k : ℝ)) ^ d := pow_le_pow_left₀ hnn h1 d
      _ = Real.exp ((d : ℝ) * Real.log (2 * (k : ℝ))) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity), mul_comm]
      _ ≤ Real.exp (L * Real.log (2 * (k : ℝ))) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hd_le (le_of_lt hlog2k_pos))

  -- Combine into lower bound on A_card:
  -- n ≤ k * A_card * d * m^2 * (2*(k-1))^d
  have hA1_real : (m : ℝ) ^ d ≤ (A_card : ℝ) * ((d : ℝ) * (m : ℝ) ^ 2 * ((k - 1 : ℕ) : ℝ) ^ d) := by
    exact_mod_cast hA1_nat
  have hmd_lb : (n : ℝ) / ((k : ℝ) * (2 : ℝ) ^ d) ≤ (m : ℝ) ^ d := by
    calc (n : ℝ) / ((k : ℝ) * (2 : ℝ) ^ d)
        = ((n : ℝ) / (k : ℝ)) / (2 : ℝ) ^ d := by rw [div_div]
      _ = (M / 2) ^ d := by rw [div_pow, hMd_eq]
      _ ≤ (m : ℝ) ^ d := pow_le_pow_left₀ (by positivity) hm_half d
  have hden_pos : (0 : ℝ) < (k : ℝ) * (d : ℝ) * (m : ℝ) ^ 2 * (2 * ((k - 1 : ℕ) : ℝ)) ^ d := by
    have hk1 : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
      have : 1 ≤ k - 1 := by omega
      exact_mod_cast this
    positivity
  have hA_mul : (n : ℝ) ≤
      (A_card : ℝ) * ((k : ℝ) * (d : ℝ) * (m : ℝ) ^ 2 * (2 * ((k - 1 : ℕ) : ℝ)) ^ d) := by
    have hmul : (n : ℝ) ≤ (k : ℝ) * (2 : ℝ) ^ d * (m : ℝ) ^ d := by
      rw [div_le_iff₀ (by positivity)] at hmd_lb
      linarith
    calc (n : ℝ) ≤ (k : ℝ) * (2 : ℝ) ^ d * (m : ℝ) ^ d := hmul
      _ ≤ (k : ℝ) * (2 : ℝ) ^ d * ((A_card : ℝ) * ((d : ℝ) * (m : ℝ) ^ 2 * ((k - 1 : ℕ) : ℝ) ^ d)) :=
          mul_le_mul_of_nonneg_left hA1_real (by positivity)
      _ = (A_card : ℝ) * ((k : ℝ) * (d : ℝ) * (m : ℝ) ^ 2 * ((2 : ℝ) ^ d * ((k - 1 : ℕ) : ℝ) ^ d)) := by ring
      _ = (A_card : ℝ) * ((k : ℝ) * (d : ℝ) * (m : ℝ) ^ 2 * (2 * ((k - 1 : ℕ) : ℝ)) ^ d) := by rw [mul_pow]

  -- Bound the denominator factor Dfac = d * m^2 * (2*(k-1))^d ≤ exp((5 + log(2k)) * L)
  have hDfac_ub : (d : ℝ) * (m : ℝ) ^ 2 * (2 * ((k - 1 : ℕ) : ℝ)) ^ d ≤
      Real.exp ((5 + Real.log (2 * (k : ℝ))) * L) := by
    have hm2_ub : (m : ℝ) ^ 2 ≤ Real.exp (4 * L) := by
      calc (m : ℝ) ^ 2 ≤ (Real.exp (2 * L)) ^ 2 := pow_le_pow_left₀ (le_of_lt hm_pos) hm_ub 2
        _ = Real.exp (4 * L) := by rw [← Real.exp_nat_mul]; ring_nf
    calc (d : ℝ) * (m : ℝ) ^ 2 * (2 * ((k - 1 : ℕ) : ℝ)) ^ d
        ≤ Real.exp L * Real.exp (4 * L) * Real.exp (L * Real.log (2 * (k : ℝ))) := by
          apply mul_le_mul
          · exact mul_le_mul hd_ub hm2_ub (by positivity) (le_of_lt (Real.exp_pos _))
          · exact h2s_ub
          · positivity
          · positivity
      _ = Real.exp ((5 + Real.log (2 * (k : ℝ))) * L) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

  -- Show A_card ≥ 2 so A_card * (A_card - 1) ≥ A_card^2 / 2
  have hA_ge2 : 2 ≤ A_card := by
    have hA_ge2_real : (2 : ℝ) ≤ (A_card : ℝ) := by
      have hk_exp : (k : ℝ) ≤ Real.exp L := by
        rw [← Real.exp_log hk_pos]
        exact Real.exp_le_exp.mpr (by linarith)
      have h2_exp : (2 : ℝ) ≤ Real.exp L := by
        have := Real.add_one_le_exp L; linarith
      have hprod_le : 2 * ((k : ℝ) * (d : ℝ) * (m : ℝ) ^ 2 * (2 * ((k - 1 : ℕ) : ℝ)) ^ d) ≤ (n : ℝ) := by
        calc 2 * ((k : ℝ) * (d : ℝ) * (m : ℝ) ^ 2 * (2 * ((k - 1 : ℕ) : ℝ)) ^ d)
            = 2 * (k : ℝ) * ((d : ℝ) * (m : ℝ) ^ 2 * (2 * ((k - 1 : ℕ) : ℝ)) ^ d) := by ring
          _ ≤ Real.exp L * Real.exp L * Real.exp ((5 + Real.log (2 * (k : ℝ))) * L) := by
              apply mul_le_mul
              · exact mul_le_mul h2_exp hk_exp (by positivity) (le_of_lt (Real.exp_pos _))
              · exact hDfac_ub
              · positivity
              · positivity
          _ = Real.exp ((7 + Real.log (2 * (k : ℝ))) * L) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp (L ^ 2) := by
              apply Real.exp_le_exp.mpr
              have h7 : 7 + Real.log (2 * (k : ℝ)) ≤ L := by dsimp [C] at hL2C; linarith
              calc (7 + Real.log (2 * (k : ℝ))) * L ≤ L * L :=
                    mul_le_mul_of_nonneg_right h7 (le_of_lt hL_pos)
                _ = L ^ 2 := (sq L).symm
          _ = (n : ℝ) := hn_eq_exp.symm
      exact le_of_mul_le_mul_right (hprod_le.trans hA_mul) hden_pos
    exact_mod_cast hA_ge2_real

  -- Cast hA2_nat safely using A_card ≥ 2
  have hA2_real : (A_card : ℝ) * ((A_card : ℝ) - 1) ≤
      2 * ((d : ℝ) * (m : ℝ) ^ 2) * (numLinesWithPointsMax k n : ℝ) := by
    have hsub : ((A_card - 1 : ℕ) : ℝ) = (A_card : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [← hsub]
    exact_mod_cast hA2_nat
  have hA_sq_le : (A_card : ℝ) ^ 2 ≤
      4 * ((d : ℝ) * (m : ℝ) ^ 2) * (numLinesWithPointsMax k n : ℝ) := by
    have hA_ge2_r : (2 : ℝ) ≤ (A_card : ℝ) := by exact_mod_cast hA_ge2
    have hhalf : (A_card : ℝ) ^ 2 ≤ 2 * ((A_card : ℝ) * ((A_card : ℝ) - 1)) := by
      have : (0 : ℝ) ≤ (A_card : ℝ) * ((A_card : ℝ) - 2) := mul_nonneg (by linarith) (by linarith)
      linarith
    linarith

  -- Combine hA_mul and hA_sq_le:
  -- n^2 ≤ A_card^2 * (k * Dfac)^2 ≤ 4 * k^2 * (d * m^2) * Dfac^2 * f_k(n)
  -- and (d * m^2) * Dfac^2 ≤ exp((5 + 10 + 2*log(2k)) * L) ≤ exp(C * L)!
  have hdm2_ub : (d : ℝ) * (m : ℝ) ^ 2 ≤ Real.exp (5 * L) := by
    have hm2_ub : (m : ℝ) ^ 2 ≤ Real.exp (4 * L) := by
      calc (m : ℝ) ^ 2 ≤ (Real.exp (2 * L)) ^ 2 := pow_le_pow_left₀ (le_of_lt hm_pos) hm_ub 2
        _ = Real.exp (4 * L) := by rw [← Real.exp_nat_mul]; ring_nf
    calc (d : ℝ) * (m : ℝ) ^ 2 ≤ Real.exp L * Real.exp (4 * L) :=
          mul_le_mul hd_ub hm2_ub (by positivity) (le_of_lt (Real.exp_pos _))
      _ = Real.exp (5 * L) := by rw [← Real.exp_add]; congr 1; ring

  have htotal_ub : ((d : ℝ) * (m : ℝ) ^ 2) * ((d : ℝ) * (m : ℝ) ^ 2 * (2 * ((k - 1 : ℕ) : ℝ)) ^ d) ^ 2 ≤
      Real.exp (C * L) := by
    have hD2 : ((d : ℝ) * (m : ℝ) ^ 2 * (2 * ((k - 1 : ℕ) : ℝ)) ^ d) ^ 2 ≤
        Real.exp ((10 + 2 * Real.log (2 * (k : ℝ))) * L) := by
      calc ((d : ℝ) * (m : ℝ) ^ 2 * (2 * ((k - 1 : ℕ) : ℝ)) ^ d) ^ 2
          ≤ (Real.exp ((5 + Real.log (2 * (k : ℝ))) * L)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hDfac_ub 2
        _ = Real.exp ((10 + 2 * Real.log (2 * (k : ℝ))) * L) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
    calc ((d : ℝ) * (m : ℝ) ^ 2) * ((d : ℝ) * (m : ℝ) ^ 2 * (2 * ((k - 1 : ℕ) : ℝ)) ^ d) ^ 2
        ≤ Real.exp (5 * L) * Real.exp ((10 + 2 * Real.log (2 * (k : ℝ))) * L) :=
          mul_le_mul hdm2_ub hD2 (by positivity) (le_of_lt (Real.exp_pos _))
      _ = Real.exp ((15 + 2 * Real.log (2 * (k : ℝ))) * L) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (C * L) := by
          apply Real.exp_le_exp.mpr
          apply mul_le_mul_of_nonneg_right _ (le_of_lt hL_pos)
          dsimp [C]; linarith

  have hnsq_le : (n : ℝ) ^ 2 ≤
      4 * (k : ℝ) ^ 2 * Real.exp (C * L) * (numLinesWithPointsMax k n : ℝ) := by
    set Dfac : ℝ := (d : ℝ) * (m : ℝ) ^ 2 * (2 * ((k - 1 : ℕ) : ℝ)) ^ d
    have h1 : (n : ℝ) ^ 2 ≤ (A_card : ℝ) ^ 2 * ((k : ℝ) ^ 2 * Dfac ^ 2) := by
      have hsq := pow_le_pow_left₀ (le_of_lt hn_pos) hA_mul 2
      have hrew : ((A_card : ℝ) * ((k : ℝ) * (d : ℝ) * (m : ℝ) ^ 2 * (2 * ((k - 1 : ℕ) : ℝ)) ^ d)) ^ 2 =
          (A_card : ℝ) ^ 2 * ((k : ℝ) ^ 2 * Dfac ^ 2) := by
        dsimp [Dfac]; ring
      exact hsq.trans_eq hrew
    calc (n : ℝ) ^ 2
        ≤ (A_card : ℝ) ^ 2 * ((k : ℝ) ^ 2 * Dfac ^ 2) := h1
      _ ≤ (4 * ((d : ℝ) * (m : ℝ) ^ 2) * (numLinesWithPointsMax k n : ℝ)) * ((k : ℝ) ^ 2 * Dfac ^ 2) :=
          mul_le_mul_of_nonneg_right hA_sq_le (by positivity)
      _ = 4 * (k : ℝ) ^ 2 * (((d : ℝ) * (m : ℝ) ^ 2) * Dfac ^ 2) * (numLinesWithPointsMax k n : ℝ) := by ring
      _ ≤ 4 * (k : ℝ) ^ 2 * Real.exp (C * L) * (numLinesWithPointsMax k n : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
          exact mul_le_mul_of_nonneg_left htotal_ub (by positivity)

  -- Rewrite c * n^(2 - C / L) = n^2 / (4 * k^2 * exp(C * L))
  have hrpow_eq : c * (n : ℝ) ^ (2 - C / L) = (n : ℝ) ^ 2 / (4 * (k : ℝ) ^ 2 * Real.exp (C * L)) := by
    rw [Real.rpow_sub hn_pos, Real.rpow_two, Real.rpow_def_of_pos hn_pos, hlogn_eq]
    have harg : L ^ 2 * (C / L) = C * L := by field_simp [ne_of_gt hL_pos]
    rw [harg]
    dsimp [c]
    field_simp [ne_of_gt hk_pos, ne_of_gt (Real.exp_pos (C * L))]
  rw [hrpow_eq, div_le_iff₀ (by positivity)]
  linarith

/-- Grünbaum (1976): for all `k ≥ 4`, `f_k(n) ≥ c * n^(1 + 1/(k-2))`.
Immediate corollary of `erdos_588.variants.solymosi_stojakovic`. -/
theorem erdos_588.variants.grunbaum :
    ∀ k : ℕ, 4 ≤ k → ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ) ^ (1 + 1 / ((k : ℝ) - 2)) ≤ (numLinesWithPointsMax k n : ℝ) := by
  intro k hk
  obtain ⟨c, hc, C, hC, hss⟩ := erdos_588.variants.solymosi_stojakovic k hk
  refine ⟨c, hc, ?_⟩
  have hev_L : ∀ᶠ n : ℕ in atTop, max 2 (2 * C) ≤ Real.sqrt (Real.log (n : ℝ)) := by
    have hlog_inf : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hsqrt_inf : Tendsto (fun n : ℕ => Real.sqrt (Real.log (n : ℝ))) atTop atTop :=
      (Filter.tendsto_atTop.mpr (fun b => by
        filter_upwards [Filter.eventually_ge_atTop (max b 0 ^ 2)] with x hx
        have hb : max b 0 ≤ Real.sqrt x := by
          rw [← Real.sqrt_sq (le_max_right b 0)]
          exact Real.sqrt_le_sqrt hx
        exact (le_max_left b 0).trans hb)).comp hlog_inf
    exact hsqrt_inf.eventually_ge_atTop (max 2 (2 * C))
  filter_upwards [hss, hev_L, Filter.eventually_ge_atTop 2] with n hn_ss hnL hn2
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hL_ge2C : 2 * C ≤ Real.sqrt (Real.log (n : ℝ)) := (le_max_right _ _).trans hnL
  have hL_pos : 0 < Real.sqrt (Real.log (n : ℝ)) := by
    have := (le_max_left 2 (2 * C)).trans hnL; linarith
  have hexp_le : 1 + 1 / ((k : ℝ) - 2) ≤ 2 - C / Real.sqrt (Real.log (n : ℝ)) := by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) - 2 := by
      have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have h1 : 1 / ((k : ℝ) - 2) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have h2 : C / Real.sqrt (Real.log (n : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hL_pos (by norm_num)]; linarith
    linarith
  calc c * (n : ℝ) ^ (1 + 1 / ((k : ℝ) - 2))
      ≤ c * (n : ℝ) ^ (2 - C / Real.sqrt (Real.log (n : ℝ))) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 hexp_le) (le_of_lt hc)
    _ ≤ (numLinesWithPointsMax k n : ℝ) := hn_ss

/-- Kárteszi (1963): for all `k ≥ 4`, `f_k(n) ≥ c * n * log n`.
Immediate corollary of `erdos_588.variants.grunbaum`. -/
theorem erdos_588.variants.karteszi :
    ∀ k : ℕ, 4 ≤ k → ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ) * Real.log (n : ℝ) ≤ (numLinesWithPointsMax k n : ℝ) := by
  intro k hk
  obtain ⟨c, hc, hgr⟩ := erdos_588.variants.grunbaum k hk
  refine ⟨c, hc, ?_⟩
  let α : ℝ := 1 / ((k : ℝ) - 2)
  have hα_pos : 0 < α := by
    have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hk2 : (0 : ℝ) < (k : ℝ) - 2 := by linarith
    dsimp [α]; positivity
  -- log n ≤ n^α eventually
  have hlog_le : ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) ≤ (n : ℝ) ^ α := by
    have hlim : Tendsto (fun x : ℝ => Real.log x / x ^ α) atTop (nhds 0) :=
      isLittleO_log_rpow_atTop hα_pos |>.tendsto_div_nhds_zero
    have hcomp := hlim.comp tendsto_natCast_atTop_atTop
    filter_upwards [hcomp.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
      Filter.eventually_ge_atTop 1] with n hn hn1
    have hpos : (0 : ℝ) < (n : ℝ) ^ α := Real.rpow_pos_of_pos (by positivity) α
    have hlt : Real.log (n : ℝ) / (n : ℝ) ^ α < 1 := hn
    rw [div_lt_one hpos] at hlt
    exact le_of_lt hlt
  filter_upwards [hgr, hlog_le, Filter.eventually_ge_atTop 1] with n hn_gr hn_log hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  calc c * (n : ℝ) * Real.log (n : ℝ)
      ≤ c * (n : ℝ) * (n : ℝ) ^ α :=
        mul_le_mul_of_nonneg_left hn_log (by positivity)
    _ = c * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ α) := by rw [Real.rpow_one]; ring
    _ = c * (n : ℝ) ^ (1 + 1 / ((k : ℝ) - 2)) := by rw [← Real.rpow_add hn_pos]
    _ ≤ (numLinesWithPointsMax k n : ℝ) := hn_gr

/-- Refutation of Erdős's speculation that Grünbaum's bound `n^(1 + 1/(k-2))` is tight:
for all `k ≥ 4`, `f_k(n) ≠ O(n^(1 + 1/(k-2)))`. -/
theorem erdos_588.variants.grunbaum_order :
    ∀ k : ℕ, 4 ≤ k →
      ¬ (fun n : ℕ ↦ (numLinesWithPointsMax k n : ℝ)) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (1 + 1 / ((k : ℝ) - 2))) := by
  intro k hk hO
  obtain ⟨c, hc, C, hC, hss⟩ := erdos_588.variants.solymosi_stojakovic k hk
  rw [Asymptotics.isBigO_iff] at hO
  obtain ⟨M, hM⟩ := hO
  -- Eventually C / √(log n) ≤ 1/4, so exponent gap ≥ 1/4, hence c * n^(1/4) > M!
  have hev_L : ∀ᶠ n : ℕ in atTop, max 2 (4 * C) ≤ Real.sqrt (Real.log (n : ℝ)) := by
    have hlog_inf : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hsqrt_inf : Tendsto (fun n : ℕ => Real.sqrt (Real.log (n : ℝ))) atTop atTop :=
      (Filter.tendsto_atTop.mpr (fun b => by
        filter_upwards [Filter.eventually_ge_atTop (max b 0 ^ 2)] with x hx
        have hb : max b 0 ≤ Real.sqrt x := by
          rw [← Real.sqrt_sq (le_max_right b 0)]
          exact Real.sqrt_le_sqrt hx
        exact (le_max_left b 0).trans hb)).comp hlog_inf
    exact hsqrt_inf.eventually_ge_atTop (max 2 (4 * C))
  have hev_rpow : ∀ᶠ n : ℕ in atTop, (|M| + 1) / c < (n : ℝ) ^ ((1 : ℝ) / 4) := by
    have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 4)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
    exact ht.eventually_gt_atTop ((|M| + 1) / c)
  have hcomb : ∀ᶠ n : ℕ in atTop, False := by
    filter_upwards [hss, hM, hev_L, hev_rpow, Filter.eventually_ge_atTop 2] with n hn_ss hn_O hnL hn_big hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have hL_ge4C : 4 * C ≤ Real.sqrt (Real.log (n : ℝ)) := (le_max_right _ _).trans hnL
    have hL_pos : 0 < Real.sqrt (Real.log (n : ℝ)) := by
      have := (le_max_left 2 (4 * C)).trans hnL; linarith
    have hk2 : (2 : ℝ) ≤ (k : ℝ) - 2 := by
      have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have h1 : 1 / ((k : ℝ) - 2) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have h2 : C / Real.sqrt (Real.log (n : ℝ)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ hL_pos (by norm_num)]; linarith
    have hexp : 1 + 1 / ((k : ℝ) - 2) + 1 / 4 ≤ 2 - C / Real.sqrt (Real.log (n : ℝ)) := by linarith
    have hM_bound : (numLinesWithPointsMax k n : ℝ) ≤
        M * (n : ℝ) ^ (1 + 1 / ((k : ℝ) - 2)) := by
      have h1' : ‖(numLinesWithPointsMax k n : ℝ)‖ = (numLinesWithPointsMax k n : ℝ) :=
        Real.norm_of_nonneg (Nat.cast_nonneg _)
      have h2' : ‖(n : ℝ) ^ (1 + 1 / ((k : ℝ) - 2))‖ = (n : ℝ) ^ (1 + 1 / ((k : ℝ) - 2)) :=
        Real.norm_of_nonneg (le_of_lt (Real.rpow_pos_of_pos hn_pos _))
      rwa [h1', h2'] at hn_O
    have hlow : c * (n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ (1 + 1 / ((k : ℝ) - 2)) ≤
        (numLinesWithPointsMax k n : ℝ) := by
      calc c * (n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ (1 + 1 / ((k : ℝ) - 2))
          = c * ((n : ℝ) ^ (1 + 1 / ((k : ℝ) - 2)) * (n : ℝ) ^ ((1 : ℝ) / 4)) := by ring
        _ = c * (n : ℝ) ^ (1 + 1 / ((k : ℝ) - 2) + 1 / 4) := by rw [← Real.rpow_add hn_pos]
        _ ≤ c * (n : ℝ) ^ (2 - C / Real.sqrt (Real.log (n : ℝ))) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 hexp) (le_of_lt hc)
        _ ≤ (numLinesWithPointsMax k n : ℝ) := hn_ss
    have hstrict : M < c * (n : ℝ) ^ ((1 : ℝ) / 4) := by
      have hdiv : |M| + 1 < c * (n : ℝ) ^ ((1 : ℝ) / 4) := (div_lt_iff₀' hc).mp hn_big
      linarith [le_abs_self M]
    have hbase_pos : 0 < (n : ℝ) ^ (1 + 1 / ((k : ℝ) - 2)) := Real.rpow_pos_of_pos hn_pos _
    have : M * (n : ℝ) ^ (1 + 1 / ((k : ℝ) - 2)) <
        c * (n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ (1 + 1 / ((k : ℝ) - 2)) :=
      mul_lt_mul_of_pos_right hstrict hbase_pos
    linarith
  rcases hcomb.exists with ⟨_, hfalse⟩
  exact hfalse

end Erdos588
