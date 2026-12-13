module

public import Erdos588.Projection
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Card

/-!
# Solymosi–Stojaković (2013) Concentric-Sphere High-Dimensional Construction

Proves the master combinatorial lower bound `numLinesWithPointsMax_lower_grid` for all `k ≥ 4`
(handling both even `k = 2r` via `r` concentric spheres in `ℝ^d` and odd `k = 2r + 1` via
`r` concentric spheres off `z₀ = 0` plus one equatorial sphere in `z₀ = 0` inside `ℝ^{d+1}`).
-/

@[expose] public section

open Set Finset EuclideanGeometry

namespace Erdos588

/-- Squared Euclidean norm on `Fin D → ℝ`. -/
def sqNorm {D : ℕ} (x : Fin D → ℝ) : ℝ :=
  ∑ i : Fin D, (x i) ^ 2

/-- Integer squared norm on `Fin D → ℤ`. -/
def sqNormInt {D : ℕ} (x : Fin D → ℤ) : ℤ :=
  ∑ i : Fin D, (x i) ^ 2

/-- Cast an integer vector to a real vector. -/
def intToReal {D : ℕ} (x : Fin D → ℤ) : Fin D → ℝ :=
  fun i => (x i : ℝ)

lemma intToReal_inj {D : ℕ} : Function.Injective (@intToReal D) := by
  intro x y h
  funext i
  exact Int.cast_injective (congrFun h i)

lemma sqNorm_intToReal {D : ℕ} (x : Fin D → ℤ) :
    sqNorm (intToReal x) = (sqNormInt x : ℝ) := by
  simp [sqNorm, sqNormInt, intToReal]

lemma sqNorm_pos_of_ne_zero {D : ℕ} {v : Fin D → ℝ} (hv : v ≠ 0) : 0 < sqNorm v := by
  have hex : ∃ i : Fin D, v i ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  obtain ⟨i, hi⟩ := hex
  have hpos : 0 < (v i) ^ 2 := sq_pos_of_ne_zero hi
  have hle : (v i) ^ 2 ≤ sqNorm v :=
    Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
  linarith

lemma sqNorm_add_smul {D : ℕ} (p v : Fin D → ℝ) (t : ℝ) :
    sqNorm (t • v + p) = sqNorm p + 2 * t * dotFin p v + t ^ 2 * sqNorm v := by
  simp only [sqNorm, dotFin, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hterm : ∀ i : Fin D, (t * v i + p i) ^ 2 =
      (p i) ^ 2 + 2 * t * (p i * v i) + t ^ 2 * (v i) ^ 2 := fun i => by ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Any three distinct collinear points in `Fin D → ℝ` cannot all lie on the same sphere `sqNorm x = R`. -/
lemma not_three_collinear_on_sphere {D : ℕ} {R : ℝ} {a b c : Fin D → ℝ}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hcol : Collinear ℝ ({a, b, c} : Set (Fin D → ℝ)))
    (ha : sqNorm a = R) (hb : sqNorm b = R) (hc : sqNorm c = R) : False := by
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
  obtain ⟨p, v, hv⟩ := hcol
  obtain ⟨α, hα⟩ := hv a (by simp)
  obtain ⟨β, hβ⟩ := hv b (by simp)
  obtain ⟨γ, hγ⟩ := hv c (by simp)
  have hαβ : α ≠ β := by intro h; apply hab; rw [hα, hβ, h]
  have hαγ : α ≠ γ := by intro h; apply hac; rw [hα, hγ, h]
  have hβγ : β ≠ γ := by intro h; apply hbc; rw [hβ, hγ, h]
  have hv0 : v ≠ 0 := by intro h; apply hab; rw [hα, hβ, h]; simp
  have hvpos : 0 < sqNorm v := sqNorm_pos_of_ne_zero hv0
  rw [vadd_eq_add] at hα hβ hγ
  rw [hα, sqNorm_add_smul] at ha
  rw [hβ, sqNorm_add_smul] at hb
  rw [hγ, sqNorm_add_smul] at hc
  have h1 : (β - α) * (2 * dotFin p v + (α + β) * sqNorm v) = 0 := by nlinarith
  have h2 : (γ - α) * (2 * dotFin p v + (α + γ) * sqNorm v) = 0 := by nlinarith
  have h1' : 2 * dotFin p v + (α + β) * sqNorm v = 0 :=
    (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hαβ.symm)
  have h2' : 2 * dotFin p v + (α + γ) * sqNorm v = 0 :=
    (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hαγ.symm)
  have h3 : (β - γ) * sqNorm v = 0 := by linarith
  have hβγ' : β - γ ≠ 0 := sub_ne_zero.mpr hβγ
  exact (mul_ne_zero hβγ' (ne_of_gt hvpos)) h3

/-- Any finite collinear subset of a sphere `sqNorm x = R` has cardinality `≤ 2`. -/
lemma collinear_sphere_card_le_two {D : ℕ} (R : ℝ) (A : Finset (Fin D → ℝ))
    (hcol : Collinear ℝ (A : Set (Fin D → ℝ)))
    (hsph : ∀ x ∈ A, sqNorm x = R) : A.card ≤ 2 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ :
      ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
    have h1 : 0 < A.card := by omega
    obtain ⟨a, ha⟩ := Finset.card_pos.mp h1
    have h2 : 0 < (A.erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
    obtain ⟨b, hb'⟩ := Finset.card_pos.mp h2
    have hba : b ≠ a := (Finset.mem_erase.mp hb').1
    have hb : b ∈ A := (Finset.mem_erase.mp hb').2
    have h3 : 0 < ((A.erase a).erase b).card := by
      rw [Finset.card_erase_of_mem hb', Finset.card_erase_of_mem ha]; omega
    obtain ⟨c, hc'⟩ := Finset.card_pos.mp h3
    have hcb : c ≠ b := (Finset.mem_erase.mp hc').1
    have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc').2).1
    have hc : c ∈ A := (Finset.mem_erase.mp (Finset.mem_erase.mp hc').2).2
    exact ⟨a, ha, b, hb, c, hc, hba.symm, hca.symm, hcb.symm⟩
  have hcol3 : Collinear ℝ ({a, b, c} : Set (Fin D → ℝ)) := by
    apply hcol.subset
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  exact not_three_collinear_on_sphere hab hac hbc hcol3 (hsph a ha) (hsph b hb) (hsph c hc)

/-- If a collinear set `A ⊆ (Fin (d+1) → ℝ)` contains a point with `0`-th coordinate nonzero,
then at most one point of `A` has `0`-th coordinate zero. -/
lemma collinear_hyperplane_card_le_one {d : ℕ} (A : Finset (Fin (d + 1) → ℝ))
    (hcol : Collinear ℝ (A : Set (Fin (d + 1) → ℝ)))
    (hoff : ∃ z ∈ A, z 0 ≠ 0) :
    (A.filter (fun x => x 0 = 0)).card ≤ 1 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt
  obtain ⟨z, hzA, hz0⟩ := hoff
  have haA : a ∈ A := (Finset.mem_filter.mp ha).1
  have ha0 : a 0 = 0 := (Finset.mem_filter.mp ha).2
  have hbA : b ∈ A := (Finset.mem_filter.mp hb).1
  have hb0 : b 0 = 0 := (Finset.mem_filter.mp hb).2
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
  obtain ⟨p, v, hv⟩ := hcol
  obtain ⟨ta, hta⟩ := hv a haA
  obtain ⟨tb, htb⟩ := hv b hbA
  obtain ⟨tz, htz⟩ := hv z hzA
  have htab : ta ≠ tb := by intro h; apply hab; rw [hta, htb, h]
  have ha0' : ta * v 0 + p 0 = 0 := by
    have := congrFun hta 0; simpa [vadd_eq_add, ha0] using this.symm
  have hb0' : tb * v 0 + p 0 = 0 := by
    have := congrFun htb 0; simpa [vadd_eq_add, hb0] using this.symm
  have hv0 : v 0 = 0 := by
    have : (ta - tb) * v 0 = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr htab)
  have hp0 : p 0 = 0 := by rw [hv0, mul_zero, zero_add] at ha0'; exact ha0'
  have hz0' : z 0 = 0 := by
    have := congrFun htz 0
    simpa [vadd_eq_add, hv0, hp0] using this
  exact hz0 hz0'

/-- The integer grid box `{0, ..., m-1}^d` inside `Fin d → ℤ`. -/
def intBox (d m : ℕ) : Finset (Fin d → ℤ) :=
  (Fintype.piFinset (fun _ : Fin d => Finset.range m)).map
    ⟨fun x i => (x i : ℤ), fun x y h => by
      funext i; exact Nat.cast_injective (congrFun h i)⟩

lemma card_intBox (d m : ℕ) : (intBox d m).card = m ^ d := by
  simp [intBox, Fintype.card_piFinset]

lemma mem_intBox_iff {d m : ℕ} {x : Fin d → ℤ} :
    x ∈ intBox d m ↔ ∀ i : Fin d, 0 ≤ x i ∧ x i < m := by
  simp only [intBox, Finset.mem_map, Fintype.mem_piFinset, Finset.mem_range]
  constructor
  · rintro ⟨f, hf, rfl⟩ i
    exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (hf i)⟩
  · intro hx
    refine ⟨fun i => (x i).toNat, fun i => ?_, ?_⟩
    · have hcast : ((x i).toNat : ℤ) < (m : ℤ) := by
        rw [Int.toNat_of_nonneg (hx i).1]; exact (hx i).2
      exact Int.ofNat_lt.mp hcast
    · funext i
      exact Int.toNat_of_nonneg (hx i).1

lemma sqNormInt_lt_of_mem_intBox {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    {x : Fin d → ℤ} (hx : x ∈ intBox d m) :
    0 ≤ sqNormInt x ∧ sqNormInt x < (d : ℤ) * (m : ℤ) ^ 2 := by
  rw [mem_intBox_iff] at hx
  constructor
  · exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
  · have hbound : ∀ i : Fin d, (x i) ^ 2 < (m : ℤ) ^ 2 := by
      intro i
      have ⟨h0, hlt⟩ := hx i
      nlinarith
    have hsum : ∑ i : Fin d, (x i) ^ 2 < ∑ _i : Fin d, (m : ℤ) ^ 2 := by
      apply Finset.sum_lt_sum_of_nonempty
      · exact ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      · intro i _; exact hbound i
    simpa [sqNormInt] using hsum

/-- Pigeonhole on `intBox d m`: finds a sphere-and-residue fiber `A ⊆ intBox d m`
and a common step squared norm `L' ≥ 1` with many ordered distinct pairs. -/
lemma pigeonhole_box_sphere_pairs {d m s : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m) (hs : 2 ≤ s) :
    ∃ (R0 : ℤ) (A : Finset (Fin d → ℤ)) (L' : ℤ) (Pairs : Finset ((Fin d → ℤ) × (Fin d → ℤ))),
      A ⊆ intBox d m ∧
      (∀ x ∈ A, sqNormInt x = R0) ∧
      (∀ x ∈ A, ∀ y ∈ A, ∀ i : Fin d, (s : ℤ) ∣ (y i - x i)) ∧
      m ^ d ≤ A.card * (d * m ^ 2 * s ^ d) ∧
      1 ≤ L' ∧
      Pairs ⊆ A.offDiag ∧
      (∀ pq ∈ Pairs, sqNormInt (fun i => (pq.2 i - pq.1 i) / (s : ℤ)) = L') ∧
      A.card * (A.card - 1) ≤ Pairs.card * (d * m ^ 2) := by
  classical
  -- Step 1: pigeonhole on (sqNormInt x, x mod s)
  let Rset : Finset ℤ := (Finset.range (d * m ^ 2)).image (fun n : ℕ => (n : ℤ))
  let Mset : Finset (Fin d → ℤ) :=
    Fintype.piFinset (fun _ : Fin d => (Finset.range s).image (fun n : ℕ => (n : ℤ)))
  let cod1 := Rset ×ˢ Mset
  let f1 : (Fin d → ℤ) → ℤ × (Fin d → ℤ) := fun x => (sqNormInt x, fun i => x i % (s : ℤ))
  have hf1 : ∀ x ∈ intBox d m, f1 x ∈ cod1 := by
    intro x hx
    rw [Finset.mem_product]
    constructor
    · obtain ⟨h0, hlt⟩ := sqNormInt_lt_of_mem_intBox hd (by omega) hx
      rw [Finset.mem_image]
      refine ⟨(sqNormInt x).toNat, Finset.mem_range.mpr ?_, Int.toNat_of_nonneg h0⟩
      have hcast : ((sqNormInt x).toNat : ℤ) < ((d * m ^ 2 : ℕ) : ℤ) := by
        rw [Int.toNat_of_nonneg h0]; push_cast; exact hlt
      exact Int.ofNat_lt.mp hcast
    · rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_image]
      have hspos : (0 : ℤ) < (s : ℤ) := by omega
      have h0 : 0 ≤ x i % (s : ℤ) := Int.emod_nonneg _ (ne_of_gt hspos)
      have hlt : x i % (s : ℤ) < (s : ℤ) := Int.emod_lt_of_pos _ hspos
      refine ⟨(x i % (s : ℤ)).toNat, Finset.mem_range.mpr ?_, Int.toNat_of_nonneg h0⟩
      omega
  have hcod1_card : cod1.card = d * m ^ 2 * s ^ d := by
    have hRcard : Rset.card = d * m ^ 2 := by
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    have hMcard : Mset.card = s ^ d := by
      rw [Fintype.card_piFinset]
      simp [Finset.card_image_of_injective _ Nat.cast_injective]
    rw [Finset.card_product, hRcard, hMcard]
  have hcod1_ne : cod1.Nonempty := by
    rw [← Finset.card_pos, hcod1_card]
    positivity
  -- Apply pigeonhole on fibers of f1
  have hsum1 : (intBox d m).card = ∑ y ∈ cod1, ((intBox d m).filter (fun x => f1 x = y)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext x; simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun hx => ⟨f1 x, hf1 x hx, hx, rfl⟩, fun ⟨_, _, hx, _⟩ => hx⟩
    · intro y1 _ y2 _ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact hne ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
  obtain ⟨⟨R0, res⟩, _, hmax1⟩ :
      ∃ y ∈ cod1, ∀ z ∈ cod1,
        ((intBox d m).filter (fun x => f1 x = z)).card ≤
        ((intBox d m).filter (fun x => f1 x = y)).card :=
    Finset.exists_max_image cod1 (fun y => ((intBox d m).filter (fun x => f1 x = y)).card) hcod1_ne
  let A : Finset (Fin d → ℤ) := (intBox d m).filter (fun x => f1 x = (R0, res))
  have hAcard : m ^ d ≤ A.card * (d * m ^ 2 * s ^ d) := by
    calc m ^ d = (intBox d m).card := (card_intBox d m).symm
      _ = ∑ y ∈ cod1, ((intBox d m).filter (fun x => f1 x = y)).card := hsum1
      _ ≤ ∑ _y ∈ cod1, A.card := Finset.sum_le_sum (fun z hz => hmax1 z hz)
      _ = cod1.card * A.card := by simp
      _ = A.card * (d * m ^ 2 * s ^ d) := by rw [hcod1_card, mul_comm]
  have hAsub : A ⊆ intBox d m := Finset.filter_subset _ _
  have hAsph : ∀ x ∈ A, sqNormInt x = R0 := by
    intro x hx
    exact congrArg Prod.fst (Finset.mem_filter.mp hx).2
  have hAmod : ∀ x ∈ A, ∀ y ∈ A, ∀ i : Fin d, (s : ℤ) ∣ (y i - x i) := by
    intro x hx y hy i
    have hxm : x i % (s : ℤ) = res i := congrFun (congrArg Prod.snd (Finset.mem_filter.mp hx).2) i
    have hym : y i % (s : ℤ) = res i := congrFun (congrArg Prod.snd (Finset.mem_filter.mp hy).2) i
    refine ⟨y i / (s : ℤ) - x i / (s : ℤ), ?_⟩
    have hx' := Int.emod_add_mul_ediv (x i) (s : ℤ)
    have hy' := Int.emod_add_mul_ediv (y i) (s : ℤ)
    linarith

  -- Step 2: pigeonhole on L' = sqNormInt ((w - u) / s) over A.offDiag
  let Lset : Finset ℤ := (Finset.Icc 1 (d * m ^ 2)).image (fun n : ℕ => (n : ℤ))
  let f2 : (Fin d → ℤ) × (Fin d → ℤ) → ℤ :=
    fun pq => sqNormInt (fun i => (pq.2 i - pq.1 i) / (s : ℤ))
  have hf2 : ∀ pq ∈ A.offDiag, f2 pq ∈ Lset := by
    intro ⟨u, w⟩ hpq
    rw [Finset.mem_offDiag] at hpq
    rcases hpq with ⟨huA, hwA, huw⟩
    have huBox := mem_intBox_iff.mp (hAsub huA)
    have hwBox := mem_intBox_iff.mp (hAsub hwA)
    have hpos : 1 ≤ f2 (u, w) := by
      have hex : ∃ i : Fin d, u i ≠ w i := by
        by_contra h; push Not at h; exact huw (funext h)
      obtain ⟨i, hi⟩ := hex
      have hdvd : (s : ℤ) ∣ (w i - u i) := hAmod u huA w hwA i
      have hqne : (w i - u i) / (s : ℤ) ≠ 0 := by
        intro hz
        have hmul := Int.ediv_mul_cancel hdvd
        rw [hz, zero_mul] at hmul
        exact hi (sub_eq_zero.mp hmul.symm).symm
      have hq1 : 1 ≤ |(w i - u i) / (s : ℤ)| := Int.one_le_abs hqne
      have hsq : 1 ≤ ((w i - u i) / (s : ℤ)) ^ 2 := by
        nlinarith [sq_abs ((w i - u i) / (s : ℤ))]
      have hle : ((w i - u i) / (s : ℤ)) ^ 2 ≤ f2 (u, w) :=
        Finset.single_le_sum (f := fun j : Fin d => ((w j - u j) / (s : ℤ)) ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      omega
    have hle : f2 (u, w) ≤ (d : ℤ) * (m : ℤ) ^ 2 := by
      have hcoord : ∀ i : Fin d, ((w i - u i) / (s : ℤ)) ^ 2 ≤ (m : ℤ) ^ 2 := by
        intro i
        have hu1 := huBox i
        have hw1 := hwBox i
        dsimp at hu1 hw1
        have hdiff : |(w i - u i)| ≤ (m : ℤ) := by
          rw [abs_le]; omega
        have hdvd : (s : ℤ) ∣ (w i - u i) := hAmod u huA w hwA i
        have hmul : (w i - u i) / (s : ℤ) * (s : ℤ) = w i - u i := Int.ediv_mul_cancel hdvd
        have hqabs : |(w i - u i) / (s : ℤ)| ≤ (m : ℤ) := by
          have hs1 : (1 : ℤ) ≤ (s : ℤ) := by omega
          have h1 : |(w i - u i) / (s : ℤ)| * 1 ≤ |(w i - u i) / (s : ℤ)| * |(s : ℤ)| := by
            apply mul_le_mul_of_nonneg_left
            · rw [abs_of_nonneg (by omega)]; exact hs1
            · exact abs_nonneg _
          rw [mul_one, ← abs_mul, hmul] at h1
          exact h1.trans hdiff
        nlinarith [sq_abs ((w i - u i) / (s : ℤ)), abs_nonneg ((w i - u i) / (s : ℤ))]
      calc f2 (u, w) = ∑ i : Fin d, ((w i - u i) / (s : ℤ)) ^ 2 := rfl
        _ ≤ ∑ _i : Fin d, (m : ℤ) ^ 2 := Finset.sum_le_sum (fun i _ => hcoord i)
        _ = (d : ℤ) * (m : ℤ) ^ 2 := by simp
    rw [Finset.mem_image]
    refine ⟨(f2 (u, w)).toNat, Finset.mem_Icc.mpr ?_, Int.toNat_of_nonneg (by omega)⟩
    have hcast : ((f2 (u, w)).toNat : ℤ) ≤ ((d * m ^ 2 : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg (by omega)]; push_cast; exact hle
    exact ⟨by omega, Int.ofNat_le.mp hcast⟩
  have hLcard : Lset.card = d * m ^ 2 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Nat.card_Icc]
    have : 1 ≤ d * m ^ 2 := by nlinarith
    omega
  have hLne : Lset.Nonempty := by
    rw [← Finset.card_pos, hLcard]; positivity
  have hsum2 : A.offDiag.card = ∑ L ∈ Lset, (A.offDiag.filter (fun pq => f2 pq = L)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext pq; simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun h => ⟨f2 pq, hf2 pq h, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
    · intro l1 _ l2 _ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro pq h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  obtain ⟨L', hL'mem, hmax2⟩ :
      ∃ L ∈ Lset, ∀ L2 ∈ Lset,
        (A.offDiag.filter (fun pq => f2 pq = L2)).card ≤
        (A.offDiag.filter (fun pq => f2 pq = L)).card :=
    Finset.exists_max_image Lset (fun L => (A.offDiag.filter (fun pq => f2 pq = L)).card) hLne
  let Pairs := A.offDiag.filter (fun pq => f2 pq = L')
  have hL'pos : 1 ≤ L' := by
    rcases Finset.mem_image.mp hL'mem with ⟨n, hn, rfl⟩
    have := (Finset.mem_Icc.mp hn).1
    omega
  have hPcard : A.card * (A.card - 1) ≤ Pairs.card * (d * m ^ 2) := by
    have hoff : A.offDiag.card = A.card * (A.card - 1) := by
      rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
    calc A.card * (A.card - 1) = A.offDiag.card := hoff.symm
      _ = ∑ L ∈ Lset, (A.offDiag.filter (fun pq => f2 pq = L)).card := hsum2
      _ ≤ ∑ _L ∈ Lset, Pairs.card := Finset.sum_le_sum (fun L hL => hmax2 L hL)
      _ = Lset.card * Pairs.card := by simp
      _ = Pairs.card * (d * m ^ 2) := by rw [hLcard, mul_comm]
  exact ⟨R0, A, L', Pairs, hAsub, hAsph, hAmod, hAcard, hL'pos,
    Finset.filter_subset _ _, fun pq hpq => (Finset.mem_filter.mp hpq).2, hPcard⟩

/-- Key algebraic identity for integer arithmetic progressions between two points on the same sphere:
if `‖x‖² = ‖x + s·v‖² = R₀` and `‖v‖² = L`, then `‖x + t·v‖² = R₀ - t(s - t)L`. -/
lemma sqNormInt_ap {D : ℕ} (x v : Fin D → ℤ) (s t : ℤ) (R0 L : ℤ)
    (hs : s ≠ 0)
    (hx : sqNormInt x = R0)
    (hy : sqNormInt (fun i => x i + s * v i) = R0)
    (hv : sqNormInt v = L) :
    sqNormInt (fun i => x i + t * v i) = R0 - t * (s - t) * L := by
  have hexp : ∀ a : ℤ, sqNormInt (fun i => x i + a * v i) =
      sqNormInt x + 2 * a * (∑ i : Fin D, x i * v i) + a ^ 2 * sqNormInt v := by
    intro a
    simp only [sqNormInt]
    have hterm : ∀ i : Fin D, (x i + a * v i) ^ 2 =
        (x i) ^ 2 + 2 * a * (x i * v i) + a ^ 2 * (v i) ^ 2 := fun i => by ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hy' := hexp s
  rw [hy, hx, hv] at hy'
  have hdot : 2 * (∑ i : Fin D, x i * v i) = -s * L := by
    have hmul : s * (2 * (∑ i : Fin D, x i * v i) + s * L) = 0 := by linarith
    have h0 := (mul_eq_zero.mp hmul).resolve_left hs
    linarith
  have ht' := hexp t
  rw [hx, hv] at ht'
  rw [ht']
  have : 2 * t * ∑ i : Fin D, x i * v i = t * (2 * ∑ i : Fin D, x i * v i) := by ring
  rw [this, hdot]
  ring

/-- Convexity of `intBox`: if `x, y ∈ intBox d m` and `y - x = s * v` with `0 ≤ t ≤ s`,
then `x + t * v ∈ intBox d m`. -/
lemma ap_mem_intBox {d m : ℕ} {x y v : Fin d → ℤ} {s t : ℤ}
    (hx : x ∈ intBox d m) (hy : y ∈ intBox d m)
    (hs : 0 < s) (ht0 : 0 ≤ t) (hts : t ≤ s)
    (hstep : ∀ i : Fin d, y i - x i = s * v i) :
    (fun i => x i + t * v i) ∈ intBox d m := by
  rw [mem_intBox_iff] at hx hy ⊢
  intro i
  have h1 := hx i
  have h2 := hy i
  have h3 := hstep i
  have hmul : s * (x i + t * v i) = (s - t) * x i + t * y i := by nlinarith
  constructor
  · have hnn : 0 ≤ s * (x i + t * v i) := by nlinarith
    nlinarith
  · have hlt : s * (x i + t * v i) < s * (m : ℤ) := by nlinarith
    nlinarith

/-- Even-`k` high-dimensional construction in `Fin d → ℝ` (`k = 2r`, `r ≥ 2`). -/
lemma highdim_even {k d m : ℕ} (hk : 4 ≤ k) (heven : Even k) (hd : 1 ≤ d) (hm : 2 ≤ m) :
    ∃ (P : Finset (Fin d → ℝ)) (Lset : Finset (AffineSubspace ℝ (Fin d → ℝ))) (A_card : ℕ),
      P.card ≤ k * m ^ d ∧
      NonCollinearFor (k + 1) (P : Set (Fin d → ℝ)) ∧
      (∀ L ∈ Lset, (∃ p ∈ (P : Set (Fin d → ℝ)), ∃ q ∈ (P : Set (Fin d → ℝ)),
        p ≠ q ∧ L = affineSpan ℝ {p, q}) ∧
        ((L : Set (Fin d → ℝ)) ∩ (P : Set (Fin d → ℝ))).ncard = k) ∧
      m ^ d ≤ A_card * (d * m ^ 2 * (k - 1) ^ d) ∧
      A_card * (A_card - 1) ≤ 2 * (d * m ^ 2) * Lset.card := by
  classical
  obtain ⟨r, hrk⟩ := heven
  have hr2 : 2 ≤ r := by omega
  let s : ℕ := k - 1
  have hs2 : 2 ≤ s := by omega
  obtain ⟨R0, A, L', Pairs, hAsub, hAsph, hAmod, hAcard, hL'pos, hPsub, hPL', hPcard⟩ :=
    pigeonhole_box_sphere_pairs (s := s) hd hm hs2
  let radii : Finset ℤ := (Finset.range r).image (fun j : ℕ => R0 - (j : ℤ) * ((s : ℤ) - j) * L')
  let P_int : Finset (Fin d → ℤ) := (intBox d m).filter (fun z => sqNormInt z ∈ radii)
  let P : Finset (Fin d → ℝ) := P_int.image intToReal

  have hPcard_le : P.card ≤ k * m ^ d := by
    calc P.card ≤ P_int.card := Finset.card_image_le
      _ ≤ (intBox d m).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = m ^ d := card_intBox d m
      _ ≤ k * m ^ d := Nat.le_mul_of_pos_left _ (by omega)

  -- No k + 1 collinear points: covered by r spheres, each contributing ≤ 2 points
  have hnc : NonCollinearFor (k + 1) (P : Set (Fin d → ℝ)) := by
    intro C hCsub hCfin hCcard hCcol
    let Cfin : Finset (Fin d → ℝ) := hCfin.toFinset
    have hCfin_card : Cfin.card = k + 1 := by
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]; exact hCcard
    have hCfin_sub : ∀ x ∈ Cfin, ∃ R ∈ radii, sqNorm x = (R : ℝ) := by
      intro x hx
      have hxP : x ∈ (P : Set (Fin d → ℝ)) := hCsub (hCfin.mem_toFinset.mp hx)
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hxP) with ⟨z, hzP, rfl⟩
      exact ⟨sqNormInt z, (Finset.mem_filter.mp hzP).2, sqNorm_intToReal z⟩
    have hcov : Cfin ⊆ radii.biUnion (fun R => Cfin.filter (fun x => sqNorm x = (R : ℝ))) := by
      intro x hx
      obtain ⟨R, hR, hsq⟩ := hCfin_sub x hx
      exact Finset.mem_biUnion.mpr ⟨R, hR, Finset.mem_filter.mpr ⟨hx, hsq⟩⟩
    have hle : Cfin.card ≤ 2 * r := by
      calc Cfin.card
          ≤ (radii.biUnion (fun R => Cfin.filter (fun x => sqNorm x = (R : ℝ)))).card :=
            Finset.card_le_card hcov
        _ ≤ ∑ R ∈ radii, (Cfin.filter (fun x => sqNorm x = (R : ℝ))).card := Finset.card_biUnion_le
        _ ≤ ∑ _R ∈ radii, 2 := by
            apply Finset.sum_le_sum
            intro R _
            apply collinear_sphere_card_le_two (R : ℝ)
            · exact hCcol.subset (by
                intro x hx
                exact hCfin.mem_toFinset.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1)
            · intro x hx; exact (Finset.mem_filter.mp hx).2
        _ = radii.card * 2 := by simp
        _ ≤ r * 2 := by
            apply Nat.mul_le_mul_right
            calc radii.card ≤ (Finset.range r).card := Finset.card_image_le
              _ = r := Finset.card_range r
        _ = 2 * r := mul_comm _ _
    omega

  -- Map each pair (u, w) ∈ Pairs to the line affineSpan {intToReal u, intToReal w}
  let lineOf : (Fin d → ℤ) × (Fin d → ℤ) → AffineSubspace ℝ (Fin d → ℝ) :=
    fun pq => affineSpan ℝ ({intToReal pq.1, intToReal pq.2} : Set (Fin d → ℝ))
  let Lset := Pairs.image lineOf

  -- Every L ∈ Lset has exact k points of P
  have hLset : ∀ L ∈ Lset,
      (∃ p ∈ (P : Set (Fin d → ℝ)), ∃ q ∈ (P : Set (Fin d → ℝ)),
        p ≠ q ∧ L = affineSpan ℝ {p, q}) ∧
      ((L : Set (Fin d → ℝ)) ∩ (P : Set (Fin d → ℝ))).ncard = k := by
    intro L hL
    rcases Finset.mem_image.mp hL with ⟨⟨u, w⟩, hpq, rfl⟩
    have hpqOff := hPsub hpq
    rw [Finset.mem_offDiag] at hpqOff
    rcases hpqOff with ⟨huA, hwA, huw⟩
    have hR0_mem : R0 ∈ radii := by
      refine Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp⟩
    have huP : intToReal u ∈ (P : Set (Fin d → ℝ)) :=
      Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hAsub huA, by rw [hAsph u huA]; exact hR0_mem⟩, rfl⟩)
    have hwP : intToReal w ∈ (P : Set (Fin d → ℝ)) :=
      Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hAsub hwA, by rw [hAsph w hwA]; exact hR0_mem⟩, rfl⟩)
    refine ⟨⟨intToReal u, huP, intToReal w, hwP, fun h => huw (intToReal_inj h), rfl⟩, ?_⟩
    -- Build the k points u + t*v for t ∈ Finset.range k
    let v : Fin d → ℤ := fun i => (w i - u i) / (s : ℤ)
    have hstep : ∀ i : Fin d, w i - u i = (s : ℤ) * v i := by
      intro i
      have hdvd := hAmod u huA w hwA i
      have := Int.ediv_mul_cancel hdvd
      linarith
    have hw_eq : (fun i => u i + (s : ℤ) * v i) = w := by
      funext i; have := hstep i; linarith
    have hvL' : sqNormInt v = L' := hPL' (u, w) hpq
    let pts : Finset (Fin d → ℝ) :=
      (Finset.range k).image (fun t : ℕ => intToReal (fun i => u i + (t : ℤ) * v i))
    have hpts_card : pts.card = k := by
      rw [Finset.card_image_of_injOn, Finset.card_range]
      intro t1 _ t2 _ heq
      have hzeq := intToReal_inj heq
      have hex : ∃ i : Fin d, v i ≠ 0 := by
        by_contra h; push Not at h
        apply huw; funext i; have := hstep i; simp [h i] at this; linarith
      obtain ⟨i, hi⟩ := hex
      have hcoord := congrFun hzeq i
      have : ((t1 : ℤ) - (t2 : ℤ)) * v i = 0 := by linarith
      have : (t1 : ℤ) = (t2 : ℤ) := sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hi)
      exact Int.ofNat.inj this
    have hpts_sub : (pts : Set (Fin d → ℝ)) ⊆
        ((lineOf (u, w) : Set (Fin d → ℝ)) ∩ (P : Set (Fin d → ℝ))) := by
      intro x hx
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨t, ht, rfl⟩
      rw [Finset.mem_range] at ht
      constructor
      · change intToReal (fun i => u i + (t : ℤ) * v i) ∈
          affineSpan ℝ ({intToReal u, intToReal w} : Set (Fin d → ℝ))
        rw [mem_affineSpan_pair_iff_line]
        refine ⟨(t : ℝ) / (s : ℝ), ?_⟩
        funext i
        have hst : (w i : ℝ) - (u i : ℝ) = (s : ℝ) * (v i : ℝ) := by exact_mod_cast hstep i
        have hsne : (s : ℝ) ≠ 0 := by positivity
        simp only [intToReal, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
          Int.cast_add, Int.cast_mul, Int.cast_natCast]
        rw [hst]
        field_simp [hsne]
        ring
      · refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨fun i => u i + (t : ℤ) * v i, ?_, rfl⟩)
        rw [Finset.mem_filter]
        refine ⟨ap_mem_intBox (hAsub huA) (hAsub hwA) (by omega) (by omega) (by omega) hstep, ?_⟩
        have hsq := sqNormInt_ap u v (s : ℤ) (t : ℤ) R0 L' (by omega)
          (hAsph u huA) (by rw [hw_eq]; exact hAsph w hwA) hvL'
        rw [hsq]
        -- j = min t (s - t) lies in Finset.range r and gives the same value
        by_cases htr : t < r
        · exact Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr htr, rfl⟩
        · refine Finset.mem_image.mpr ⟨s - t, Finset.mem_range.mpr (by omega), ?_⟩
          have hsub : ((s - t : ℕ) : ℤ) = (s : ℤ) - (t : ℤ) := by omega
          rw [hsub]; ring
    have hge : k ≤ ((lineOf (u, w) : Set (Fin d → ℝ)) ∩ (P : Set (Fin d → ℝ))).ncard := by
      calc k = pts.card := hpts_card.symm
        _ = (pts : Set (Fin d → ℝ)).ncard := (Set.ncard_coe_finset pts).symm
        _ ≤ _ := Set.ncard_le_ncard hpts_sub (P.finite_toSet.subset Set.inter_subset_right)
    have hle : ((lineOf (u, w) : Set (Fin d → ℝ)) ∩ (P : Set (Fin d → ℝ))).ncard ≤ k := by
      by_contra hgt
      push Not at hgt
      have hfin : ((lineOf (u, w) : Set (Fin d → ℝ)) ∩ (P : Set (Fin d → ℝ))).Finite :=
        P.finite_toSet.subset Set.inter_subset_right
      obtain ⟨T, hTsub, hTcard⟩ :=
        Finset.exists_subset_card_eq (show k + 1 ≤ hfin.toFinset.card by
          rw [← Set.ncard_coe_finset, hfin.coe_toFinset]; omega)
      apply hnc (T : Set (Fin d → ℝ))
      · intro x hx
        have := hfin.mem_toFinset.mp (hTsub (Finset.mem_coe.mp hx))
        exact this.2
      · exact T.finite_toSet
      · rw [Set.ncard_coe_finset]; exact hTcard
      · rw [collinear_iff_exists_forall_eq_smul_vadd]
        refine ⟨intToReal u, intToReal w - intToReal u, fun x hx => ?_⟩
        have hxL : x ∈ affineSpan ℝ ({intToReal u, intToReal w} : Set (Fin d → ℝ)) :=
          (hfin.mem_toFinset.mp (hTsub (Finset.mem_coe.mp hx))).1
        rw [mem_affineSpan_pair_iff_line] at hxL
        obtain ⟨α, hα⟩ := hxL
        exact ⟨α, by rw [hα, vadd_eq_add]⟩
    omega

  -- Each line in Lset has at most 2 preimages in Pairs (since line ∩ S(R0) has ≤ 2 points!)
  have hfiber_le_two : ∀ L ∈ Lset, (Pairs.filter (fun pq => lineOf pq = L)).card ≤ 2 := by
    intro L hL
    rcases Finset.mem_image.mp hL with ⟨⟨u0, w0⟩, hpq0, rfl⟩
    have hpq0Off := hPsub hpq0
    rw [Finset.mem_offDiag] at hpq0Off
    rcases hpq0Off with ⟨hu0A, hw0A, hu0w0⟩
    have hsub2 : Pairs.filter (fun pq => lineOf pq = lineOf (u0, w0)) ⊆
        ({(u0, w0), (w0, u0)} : Finset ((Fin d → ℤ) × (Fin d → ℤ))) := by
      intro ⟨u, w⟩ hmem
      rw [Finset.mem_filter] at hmem
      rcases hmem with ⟨hpq, hLeq⟩
      have hpqOff := hPsub hpq
      rw [Finset.mem_offDiag] at hpqOff
      rcases hpqOff with ⟨huA, hwA, huw⟩
      have hinL : ∀ z : Fin d → ℤ, intToReal z ∈ lineOf (u0, w0) → sqNormInt z = R0 →
          z = u0 ∨ z = w0 := by
        intro z hzL hzR
        by_contra hne
        push Not at hne
        have hcol : Collinear ℝ ({intToReal u0, intToReal w0, intToReal z} : Set (Fin d → ℝ)) := by
          rw [collinear_iff_exists_forall_eq_smul_vadd]
          refine ⟨intToReal u0, intToReal w0 - intToReal u0, fun x hx => ?_⟩
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
          rcases hx with rfl | rfl | rfl
          · exact ⟨0, by simp⟩
          · exact ⟨1, by simp [vadd_eq_add]⟩
          · change intToReal z ∈ affineSpan ℝ ({intToReal u0, intToReal w0} : Set (Fin d → ℝ)) at hzL
            rw [mem_affineSpan_pair_iff_line] at hzL
            obtain ⟨α, hα⟩ := hzL
            exact ⟨α, by rw [hα, vadd_eq_add]⟩
        exact not_three_collinear_on_sphere
          (fun h => hu0w0 (intToReal_inj h))
          (fun h => hne.1 (intToReal_inj h).symm)
          (fun h => hne.2 (intToReal_inj h).symm)
          hcol
          (by rw [sqNorm_intToReal, hAsph u0 hu0A])
          (by rw [sqNorm_intToReal, hAsph w0 hw0A])
          (by rw [sqNorm_intToReal, hzR])
      have hu_in : intToReal u ∈ lineOf (u0, w0) := by
        rw [← hLeq]; exact subset_affineSpan ℝ _ (by simp)
      have hw_in : intToReal w ∈ lineOf (u0, w0) := by
        rw [← hLeq]; exact subset_affineSpan ℝ _ (by simp)
      have hu_cases := hinL u hu_in (hAsph u huA)
      have hw_cases := hinL w hw_in (hAsph w hwA)
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      rcases hu_cases with rfl | rfl <;> rcases hw_cases with rfl | rfl
      · exact absurd rfl huw
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact absurd rfl huw
    calc (Pairs.filter (fun pq => lineOf pq = lineOf (u0, w0))).card
        ≤ ({(u0, w0), (w0, u0)} : Finset _).card := Finset.card_le_card hsub2
      _ ≤ 2 := Finset.card_le_two

  have hPairs_le : Pairs.card ≤ 2 * Lset.card := by
    have hsum : Pairs.card = ∑ L ∈ Lset, (Pairs.filter (fun pq => lineOf pq = L)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext pq; simp only [Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨fun h => ⟨lineOf pq, Finset.mem_image_of_mem _ h, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
      · intro l1 _ l2 _ hne
        dsimp [Function.onFun]
        rw [Finset.disjoint_left]
        intro pq h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    calc Pairs.card = ∑ L ∈ Lset, (Pairs.filter (fun pq => lineOf pq = L)).card := hsum
      _ ≤ ∑ _L ∈ Lset, 2 := Finset.sum_le_sum hfiber_le_two
      _ = 2 * Lset.card := by simp [mul_comm]

  refine ⟨P, Lset, A.card, hPcard_le, hnc, hLset, hAcard, ?_⟩
  calc A.card * (A.card - 1) ≤ Pairs.card * (d * m ^ 2) := hPcard
    _ ≤ (2 * Lset.card) * (d * m ^ 2) := Nat.mul_le_mul_right _ hPairs_le
    _ = 2 * (d * m ^ 2) * Lset.card := by ring

/-- Odd-`k` high-dimensional construction in `Fin (d + 1) → ℝ` (`k = 2r + 1`, `r ≥ 2`). -/
lemma highdim_odd {k d m : ℕ} (hk : 4 ≤ k) (hodd : Odd k) (hd : 1 ≤ d) (hm : 2 ≤ m) :
    ∃ (P : Finset (Fin (d + 1) → ℝ)) (Lset : Finset (AffineSubspace ℝ (Fin (d + 1) → ℝ))) (A_card : ℕ),
      P.card ≤ k * m ^ d ∧
      NonCollinearFor (k + 1) (P : Set (Fin (d + 1) → ℝ)) ∧
      (∀ L ∈ Lset, (∃ p ∈ (P : Set (Fin (d + 1) → ℝ)), ∃ q ∈ (P : Set (Fin (d + 1) → ℝ)),
        p ≠ q ∧ L = affineSpan ℝ {p, q}) ∧
        ((L : Set (Fin (d + 1) → ℝ)) ∩ (P : Set (Fin (d + 1) → ℝ))).ncard = k) ∧
      m ^ d ≤ A_card * (d * m ^ 2 * (k - 1) ^ d) ∧
      A_card * (A_card - 1) ≤ 2 * (d * m ^ 2) * Lset.card := by
  classical
  obtain ⟨r, hrk⟩ := hodd
  have hr2 : 2 ≤ r := by omega
  let s : ℕ := k - 1
  have hs_eq : s = 2 * r := by omega
  have hs2 : 2 ≤ s := by omega
  obtain ⟨R0', A, L', Pairs, hAsub, hAsph, hAmod, hAcard, hL'pos, hPsub, hPL', hPcard⟩ :=
    pigeonhole_box_sphere_pairs (s := s) hd hm hs2

  -- Ambient box: {-r, ..., r} × intBox d m inside Fin (d+1) → ℤ
  let z0Set : Finset ℤ := Finset.Icc (-(r : ℤ)) (r : ℤ)
  have hz0_card : z0Set.card = k := by
    have : z0Set.card = (2 * r + 1 : ℕ) := by
      simp [z0Set, Int.card_Icc]; omega
    omega
  let ambBox : Finset (Fin (d + 1) → ℤ) :=
    (z0Set ×ˢ intBox d m).image (fun p => Fin.cons p.1 p.2)
  have hamb_card : ambBox.card ≤ k * m ^ d := by
    calc ambBox.card ≤ (z0Set ×ˢ intBox d m).card := Finset.card_image_le
      _ = z0Set.card * (intBox d m).card := Finset.card_product _ _
      _ = k * m ^ d := by rw [hz0_card, card_intBox]

  let R0 : ℤ := (r : ℤ) ^ 2 + R0'
  let L : ℤ := L' + 1
  let outRadii : Finset ℤ := (Finset.range r).image (fun j : ℕ => R0 - (j : ℤ) * ((s : ℤ) - j) * L)
  let Rmid : ℤ := R0 - (r : ℤ) * ((s : ℤ) - r) * L
  let P_int : Finset (Fin (d + 1) → ℤ) :=
    ambBox.filter (fun z => (z 0 = 0 ∧ sqNormInt z = Rmid) ∨ (z 0 ≠ 0 ∧ sqNormInt z ∈ outRadii))
  let P : Finset (Fin (d + 1) → ℝ) := P_int.image intToReal

  have hPcard_le : P.card ≤ k * m ^ d := by
    calc P.card ≤ P_int.card := Finset.card_image_le
      _ ≤ ambBox.card := Finset.card_le_card (Finset.filter_subset _ _)
      _ ≤ k * m ^ d := hamb_card

  -- No k + 1 collinear points
  have hnc : NonCollinearFor (k + 1) (P : Set (Fin (d + 1) → ℝ)) := by
    intro C hCsub hCfin hCcard hCcol
    let Cfin : Finset (Fin (d + 1) → ℝ) := hCfin.toFinset
    have hCfin_card : Cfin.card = k + 1 := by
      rw [← Set.ncard_coe_finset, hCfin.coe_toFinset]; exact hCcard
    have hCprop : ∀ x ∈ Cfin, (x 0 = 0 ∧ sqNorm x = (Rmid : ℝ)) ∨
        (x 0 ≠ 0 ∧ ∃ R ∈ outRadii, sqNorm x = (R : ℝ)) := by
      intro x hx
      have hxP : x ∈ (P : Set (Fin (d + 1) → ℝ)) := hCsub (hCfin.mem_toFinset.mp hx)
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hxP) with ⟨z, hzP, rfl⟩
      rcases (Finset.mem_filter.mp hzP).2 with ⟨hz0, hzsq⟩ | ⟨hz0, hzsq⟩
      · left; exact ⟨by simp [intToReal, hz0], by rw [sqNorm_intToReal, hzsq]⟩
      · right; exact ⟨by simp [intToReal, hz0], sqNormInt z, hzsq, sqNorm_intToReal z⟩
    by_cases hoff : ∃ z ∈ Cfin, z 0 ≠ 0
    · -- Off-hyperplane line: ≤ 1 point with z 0 = 0, and ≤ 2r points on outRadii
      let C0 := Cfin.filter (fun x => x 0 = 0)
      let C1 := Cfin.filter (fun x => x 0 ≠ 0)
      have hC0_le : C0.card ≤ 1 := collinear_hyperplane_card_le_one Cfin
        (by rwa [hCfin.coe_toFinset]) hoff
      have hcov1 : C1 ⊆ outRadii.biUnion (fun R => C1.filter (fun x => sqNorm x = (R : ℝ))) := by
        intro x hx
        have hxC := (Finset.mem_filter.mp hx).1
        have hx0 := (Finset.mem_filter.mp hx).2
        rcases hCprop x hxC with ⟨h0, _⟩ | ⟨_, R, hR, hsq⟩
        · exact absurd h0 hx0
        · exact Finset.mem_biUnion.mpr ⟨R, hR, Finset.mem_filter.mpr ⟨hx, hsq⟩⟩
      have hC1_le : C1.card ≤ 2 * r := by
        calc C1.card
            ≤ (outRadii.biUnion (fun R => C1.filter (fun x => sqNorm x = (R : ℝ)))).card :=
              Finset.card_le_card hcov1
          _ ≤ ∑ R ∈ outRadii, (C1.filter (fun x => sqNorm x = (R : ℝ))).card := Finset.card_biUnion_le
          _ ≤ ∑ _R ∈ outRadii, 2 := by
              apply Finset.sum_le_sum
              intro R _
              apply collinear_sphere_card_le_two (R : ℝ)
              · exact hCcol.subset (by
                  intro x hx
                  have hx1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1
                  exact hCfin.mem_toFinset.mp (Finset.mem_filter.mp hx1).1)
              · intro x hx; exact (Finset.mem_filter.mp hx).2
          _ = outRadii.card * 2 := by simp
          _ ≤ r * 2 := Nat.mul_le_mul_right 2
              ((Finset.card_image_le).trans (by rw [Finset.card_range]))
          _ = 2 * r := mul_comm _ _
      have hsplit : Cfin.card = C0.card + C1.card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext x; simp only [C0, C1, Finset.mem_union, Finset.mem_filter]
          tauto
        · rw [Finset.disjoint_left]
          intro x hx0 hx1
          exact (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hx0).2
      omega
    · -- Line inside z 0 = 0: all points on single sphere Rmid, so ≤ 2 < k + 1
      push Not at hoff
      have hle2 : Cfin.card ≤ 2 := by
        apply collinear_sphere_card_le_two (Rmid : ℝ)
        · rwa [hCfin.coe_toFinset]
        · intro x hx
          rcases hCprop x hx with ⟨_, hsq⟩ | ⟨h0, _⟩
          · exact hsq
          · exact absurd (hoff x hx) h0
      omega

  -- Lift pair (u, w) ∈ Pairs to (u⁺, w⁻) with u⁺ = (+r, u), w⁻ = (-r, w)
  let liftPlus : (Fin d → ℤ) → (Fin (d + 1) → ℤ) := fun u => Fin.cons (r : ℤ) u
  let liftMinus : (Fin d → ℤ) → (Fin (d + 1) → ℤ) := fun w => Fin.cons (-(r : ℤ)) w
  have hsq_cons : ∀ (a : ℤ) (u : Fin d → ℤ), sqNormInt (Fin.cons a u) = a ^ 2 + sqNormInt u := by
    intro a u
    simp [sqNormInt, Fin.sum_univ_succ]
  let lineOf : (Fin d → ℤ) × (Fin d → ℤ) → AffineSubspace ℝ (Fin (d + 1) → ℝ) :=
    fun pq => affineSpan ℝ ({intToReal (liftPlus pq.1), intToReal (liftMinus pq.2)} : Set (Fin (d + 1) → ℝ))
  let Lset := Pairs.image lineOf

  have hR0_mem : R0 ∈ outRadii :=
    Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp⟩

  have hLset : ∀ L ∈ Lset,
      (∃ p ∈ (P : Set (Fin (d + 1) → ℝ)), ∃ q ∈ (P : Set (Fin (d + 1) → ℝ)),
        p ≠ q ∧ L = affineSpan ℝ {p, q}) ∧
      ((L : Set (Fin (d + 1) → ℝ)) ∩ (P : Set (Fin (d + 1) → ℝ))).ncard = k := by
    intro Lin hLin
    rcases Finset.mem_image.mp hLin with ⟨⟨u, w⟩, hpq, rfl⟩
    have hpqOff := hPsub hpq
    rw [Finset.mem_offDiag] at hpqOff
    rcases hpqOff with ⟨huA, hwA, _⟩
    let x := liftPlus u
    let y := liftMinus w
    have hxy : x ≠ y := by
      intro h; have h0 := congrFun h 0; simp [x, y, liftPlus, liftMinus] at h0; omega
    have hxP : intToReal x ∈ (P : Set (Fin (d + 1) → ℝ)) := by
      refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨?_, Or.inr ⟨?_, ?_⟩⟩, rfl⟩)
      · exact Finset.mem_image.mpr ⟨((r : ℤ), u),
          Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, hAsub huA⟩, rfl⟩
      · simp [x, liftPlus]; omega
      · rw [hsq_cons, hAsph u huA]; exact hR0_mem
    have hyP : intToReal y ∈ (P : Set (Fin (d + 1) → ℝ)) := by
      refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨?_, Or.inr ⟨?_, ?_⟩⟩, rfl⟩)
      · exact Finset.mem_image.mpr ⟨(-(r : ℤ), w),
          Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, hAsub hwA⟩, rfl⟩
      · simp [y, liftMinus]; omega
      · rw [hsq_cons, neg_sq, hAsph w hwA]; exact hR0_mem
    refine ⟨⟨intToReal x, hxP, intToReal y, hyP, fun h => hxy (intToReal_inj h), rfl⟩, ?_⟩
    -- Build the k points x + t*v where v = (-1, (w - u) / s)
    let v' : Fin d → ℤ := fun i => (w i - u i) / (s : ℤ)
    let v : Fin (d + 1) → ℤ := Fin.cons (-1) v'
    have hstep' : ∀ i : Fin d, w i - u i = (s : ℤ) * v' i := by
      intro i
      have := Int.ediv_mul_cancel (hAmod u huA w hwA i)
      linarith
    have hstep : ∀ i : Fin (d + 1), y i - x i = (s : ℤ) * v i := by
      intro i
      refine Fin.cases ?_ ?_ i
      · simp [x, y, v, liftPlus, liftMinus, hs_eq]; ring
      · intro j; simpa [x, y, v, liftPlus, liftMinus] using hstep' j
    have hy_eq : (fun i => x i + (s : ℤ) * v i) = y := by
      funext i; have := hstep i; linarith
    have hvL : sqNormInt v = L := by
      rw [hsq_cons, hPL' (u, w) hpq]; ring
    let pts : Finset (Fin (d + 1) → ℝ) :=
      (Finset.range k).image (fun t : ℕ => intToReal (fun i => x i + (t : ℤ) * v i))
    have hpts_card : pts.card = k := by
      rw [Finset.card_image_of_injOn, Finset.card_range]
      intro t1 _ t2 _ heq
      have h0 := congrFun (intToReal_inj heq) 0
      simp only [x, v, liftPlus, Fin.cons_zero] at h0
      omega
    have hpts_sub : (pts : Set (Fin (d + 1) → ℝ)) ⊆
        ((lineOf (u, w) : Set (Fin (d + 1) → ℝ)) ∩ (P : Set (Fin (d + 1) → ℝ))) := by
      intro p hp
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hp) with ⟨t, ht, rfl⟩
      rw [Finset.mem_range] at ht
      constructor
      · change intToReal (fun i => x i + (t : ℤ) * v i) ∈
          affineSpan ℝ ({intToReal x, intToReal y} : Set (Fin (d + 1) → ℝ))
        rw [mem_affineSpan_pair_iff_line]
        refine ⟨(t : ℝ) / (s : ℝ), ?_⟩
        funext i
        have hst : (y i : ℝ) - (x i : ℝ) = (s : ℝ) * (v i : ℝ) := by exact_mod_cast hstep i
        have hsne : (s : ℝ) ≠ 0 := by positivity
        simp only [intToReal, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
          Int.cast_add, Int.cast_mul, Int.cast_natCast]
        rw [hst]
        field_simp [hsne]
        ring
      · refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨fun i => x i + (t : ℤ) * v i, ?_, rfl⟩)
        rw [Finset.mem_filter]
        constructor
        · -- Lies in ambBox
          have hcons_eq : (fun i => x i + (t : ℤ) * v i) =
              Fin.cons ((r : ℤ) - (t : ℤ)) (fun j => u j + (t : ℤ) * v' j) := by
            funext i
            refine Fin.cases ?_ ?_ i
            · simp [x, v, liftPlus]; ring
            · intro j; simp [x, v, liftPlus]
          rw [hcons_eq]
          refine Finset.mem_image.mpr ⟨((r : ℤ) - (t : ℤ), fun j => u j + (t : ℤ) * v' j), ?_, rfl⟩
          rw [Finset.mem_product]
          exact ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
            ap_mem_intBox (hAsub huA) (hAsub hwA) (by omega) (by omega) (by omega) hstep'⟩
        · have hsq := sqNormInt_ap x v (s : ℤ) (t : ℤ) R0 L (by omega)
            (by rw [hsq_cons, hAsph u huA]) (by rw [hy_eq, hsq_cons, neg_sq, hAsph w hwA]) hvL
          rw [hsq]
          by_cases htr : t = r
          · left
            refine ⟨by simp [x, v, liftPlus, htr], by rw [htr]⟩
          · right
            refine ⟨by simp [x, v, liftPlus]; omega, ?_⟩
            by_cases hlt : t < r
            · exact Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr hlt, rfl⟩
            · refine Finset.mem_image.mpr ⟨s - t, Finset.mem_range.mpr (by omega), ?_⟩
              have hsub : ((s - t : ℕ) : ℤ) = (s : ℤ) - (t : ℤ) := by omega
              rw [hsub]; ring
    have hge : k ≤ ((lineOf (u, w) : Set (Fin (d + 1) → ℝ)) ∩ (P : Set (Fin (d + 1) → ℝ))).ncard := by
      calc k = pts.card := hpts_card.symm
        _ = (pts : Set (Fin (d + 1) → ℝ)).ncard := (Set.ncard_coe_finset pts).symm
        _ ≤ _ := Set.ncard_le_ncard hpts_sub (P.finite_toSet.subset Set.inter_subset_right)
    have hle : ((lineOf (u, w) : Set (Fin (d + 1) → ℝ)) ∩ (P : Set (Fin (d + 1) → ℝ))).ncard ≤ k := by
      by_contra hgt
      push Not at hgt
      have hfin : ((lineOf (u, w) : Set (Fin (d + 1) → ℝ)) ∩ (P : Set (Fin (d + 1) → ℝ))).Finite :=
        P.finite_toSet.subset Set.inter_subset_right
      obtain ⟨T, hTsub, hTcard⟩ :=
        Finset.exists_subset_card_eq (show k + 1 ≤ hfin.toFinset.card by
          rw [← Set.ncard_coe_finset, hfin.coe_toFinset]; omega)
      apply hnc (T : Set (Fin (d + 1) → ℝ))
      · intro z hz; exact (hfin.mem_toFinset.mp (hTsub (Finset.mem_coe.mp hz))).2
      · exact T.finite_toSet
      · rw [Set.ncard_coe_finset]; exact hTcard
      · rw [collinear_iff_exists_forall_eq_smul_vadd]
        refine ⟨intToReal x, intToReal y - intToReal x, fun z hz => ?_⟩
        have hzL : z ∈ affineSpan ℝ ({intToReal x, intToReal y} : Set (Fin (d + 1) → ℝ)) :=
          (hfin.mem_toFinset.mp (hTsub (Finset.mem_coe.mp hz))).1
        rw [mem_affineSpan_pair_iff_line] at hzL
        obtain ⟨α, hα⟩ := hzL
        exact ⟨α, by rw [hα, vadd_eq_add]⟩
    omega

  -- lineOf is INJECTIVE on Pairs (since u⁺ has 0-th coord +r and w⁻ has 0-th coord -r!)
  have hlineOf_inj : Set.InjOn lineOf (Pairs : Set ((Fin d → ℤ) × (Fin d → ℤ))) := by
    intro ⟨u1, w1⟩ h1 ⟨u2, w2⟩ h2 hLeq
    have h1Off := Finset.mem_offDiag.mp (hPsub h1)
    have h2Off := Finset.mem_offDiag.mp (hPsub h2)
    have hxy1 : liftPlus u1 ≠ liftMinus w1 := by
      intro h; have := congrFun h 0; simp [liftPlus, liftMinus] at this; omega
    have hinL : ∀ z : Fin (d + 1) → ℤ, intToReal z ∈ lineOf (u1, w1) → sqNormInt z = R0 →
        z = liftPlus u1 ∨ z = liftMinus w1 := by
      intro z hzL hzR
      by_contra hne
      push Not at hne
      have hcol : Collinear ℝ ({intToReal (liftPlus u1), intToReal (liftMinus w1), intToReal z} :
          Set (Fin (d + 1) → ℝ)) := by
        rw [collinear_iff_exists_forall_eq_smul_vadd]
        refine ⟨intToReal (liftPlus u1), intToReal (liftMinus w1) - intToReal (liftPlus u1), fun q hq => ?_⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
        rcases hq with rfl | rfl | rfl
        · exact ⟨0, by simp⟩
        · exact ⟨1, by simp [vadd_eq_add]⟩
        · change intToReal z ∈ affineSpan ℝ ({intToReal (liftPlus u1), intToReal (liftMinus w1)} :
            Set (Fin (d + 1) → ℝ)) at hzL
          rw [mem_affineSpan_pair_iff_line] at hzL
          obtain ⟨α, hα⟩ := hzL
          exact ⟨α, by rw [hα, vadd_eq_add]⟩
      exact not_three_collinear_on_sphere
        (fun h => hxy1 (intToReal_inj h))
        (fun h => hne.1 (intToReal_inj h).symm)
        (fun h => hne.2 (intToReal_inj h).symm)
        hcol
        (by rw [sqNorm_intToReal, hsq_cons, hAsph u1 h1Off.1])
        (by rw [sqNorm_intToReal, hsq_cons, neg_sq, hAsph w1 h1Off.2.1])
        (by rw [sqNorm_intToReal, hzR])
    have hu2_in : intToReal (liftPlus u2) ∈ lineOf (u1, w1) := by
      rw [hLeq]; exact subset_affineSpan ℝ _ (by simp)
    have hw2_in : intToReal (liftMinus w2) ∈ lineOf (u1, w1) := by
      rw [hLeq]; exact subset_affineSpan ℝ _ (by simp)
    have hu2_c := hinL (liftPlus u2) hu2_in (by rw [hsq_cons, hAsph u2 h2Off.1])
    have hw2_c := hinL (liftMinus w2) hw2_in (by rw [hsq_cons, neg_sq, hAsph w2 h2Off.2.1])
    have hu_eq : u2 = u1 := by
      rcases hu2_c with h | h
      · funext j; have := congrFun h j.succ; simpa [liftPlus] using this
      · have := congrFun h 0; simp [liftPlus, liftMinus] at this; omega
    have hw_eq : w2 = w1 := by
      rcases hw2_c with h | h
      · have := congrFun h 0; simp [liftPlus, liftMinus] at this; omega
      · funext j; have := congrFun h j.succ; simpa [liftMinus] using this
    exact Prod.ext hu_eq.symm hw_eq.symm

  have hLcard : Lset.card = Pairs.card := Finset.card_image_of_injOn hlineOf_inj
  refine ⟨P, Lset, A.card, hPcard_le, hnc, hLset, hAcard, ?_⟩
  calc A.card * (A.card - 1) ≤ Pairs.card * (d * m ^ 2) := hPcard
    _ = Lset.card * (d * m ^ 2) := by rw [hLcard]
    _ = 1 * ((d * m ^ 2) * Lset.card) := by ring
    _ ≤ 2 * ((d * m ^ 2) * Lset.card) := Nat.mul_le_mul_right _ (by omega)
    _ = 2 * (d * m ^ 2) * Lset.card := by ring

/-- Master combinatorial lower bound for `numLinesWithPointsMax k n` via grid parameters `(d, m)`. -/
theorem numLinesWithPointsMax_lower_grid {k d m n : ℕ}
    (hk : 4 ≤ k) (hd : 1 ≤ d) (hm : 2 ≤ m) (hn : k * m ^ d ≤ n) :
    ∃ A_card : ℕ,
      m ^ d ≤ A_card * (d * m ^ 2 * (k - 1) ^ d) ∧
      A_card * (A_card - 1) ≤ 2 * (d * m ^ 2) * numLinesWithPointsMax k n := by
  classical
  have helper : ∀ {D : ℕ} (P : Finset (Fin D → ℝ))
      (Lset : Finset (AffineSubspace ℝ (Fin D → ℝ))),
      P.card ≤ k * m ^ d →
      NonCollinearFor (k + 1) (P : Set (Fin D → ℝ)) →
      (∀ L ∈ Lset, (∃ p ∈ (P : Set (Fin D → ℝ)), ∃ q ∈ (P : Set (Fin D → ℝ)),
        p ≠ q ∧ L = affineSpan ℝ {p, q}) ∧
        ((L : Set (Fin D → ℝ)) ∩ (P : Set (Fin D → ℝ))).ncard = k) →
      Lset.card ≤ numLinesWithPointsMax k n := by
    intro D P Lset hPcard hnc hLset
    obtain ⟨π, hinj, hrefl⟩ := exists_generic_projection P
    obtain ⟨hncπ, hLle⟩ := projection_preserves_lines (by omega) P hnc π hinj hrefl
    let S : Finset ℝ² := P.image π
    have hScoe : (S : Set ℝ²) = π '' (P : Set (Fin D → ℝ)) := by simp [S]
    have hScard : S.card ≤ n := (Finset.card_image_le.trans hPcard).trans hn
    have hSnc : NonCollinearFor (k + 1) (S : Set ℝ²) := by rwa [hScoe]
    obtain ⟨T, hTcard, hTnc, hTlines⟩ := pad_planar_set (by omega) S hScard hSnc
    have hTmem : (linesWithPointsFor k (T : Set ℝ²)).ncard ∈
        {((linesWithPointsFor k U).ncard) | (U : Set ℝ²)
          (_ : U.ncard = n) (_ : U.Finite) (_ : NonCollinearFor (k + 1) U)} :=
      ⟨(T : Set ℝ²), by rw [Set.ncard_coe_finset]; exact hTcard, T.finite_toSet, hTnc, rfl⟩
    calc Lset.card ≤ (linesWithPointsFor k (π '' (P : Set (Fin D → ℝ)))).ncard := hLle Lset hLset
      _ = (linesWithPointsFor k (S : Set ℝ²)).ncard := by rw [hScoe]
      _ ≤ (linesWithPointsFor k (T : Set ℝ²)).ncard := hTlines
      _ ≤ numLinesWithPointsMax k n := le_csSup (bddAbove_lines_set k n) hTmem
  rcases Nat.even_or_odd k with hev | hodd
  · obtain ⟨P, Lset, A_card, hPcard, hnc, hLset, hA1, hA2⟩ := highdim_even hk hev hd hm
    have hLle := helper P Lset hPcard hnc hLset
    exact ⟨A_card, hA1, hA2.trans (Nat.mul_le_mul_left _ hLle)⟩
  · obtain ⟨P, Lset, A_card, hPcard, hnc, hLset, hA1, hA2⟩ := highdim_odd hk hodd hd hm
    have hLle := helper P Lset hPcard hnc hLset
    exact ⟨A_card, hA1, hA2.trans (Nat.mul_le_mul_left _ hLle)⟩

end Erdos588
