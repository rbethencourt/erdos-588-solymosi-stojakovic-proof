module

public import Erdos588.Defs
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Generic Moment-Curve Projection `ℝ^D → ℝ²` and Planar Padding

Provides:
1. `exists_moment_curve_avoid`: for any finite set of nonzero vectors in `Fin D → ℝ`,
   there exists `t : ℝ` whose moment vector `(1, t, t^2, ...)` has nonzero dot product
   with every vector in the set.
2. `exists_generic_projection`: for any finite set `P ⊆ (Fin D → ℝ)`, there exists an
   ℝ-linear map `π : (Fin D → ℝ) →ₗ[ℝ] ℝ²` injective on `P` that reflects collinearity
   of every triple in `P`.
3. `pad_planar_set`: adds `n - S.ncard` general-position points in `ℝ²` preserving
   `NonCollinearFor (k + 1)` and not decreasing `(linesWithPointsFor k S).ncard`.
4. `bddAbove_lines_set`: upper bound on the set in `numLinesWithPointsMax`.
-/

@[expose] public section

open Set Finset EuclideanGeometry

namespace Erdos588

/-- Dot product on `Fin D → ℝ`. -/
def dotFin {D : ℕ} (u v : Fin D → ℝ) : ℝ :=
  ∑ i : Fin D, u i * v i

/-- Moment curve vector `(t^0, t^1, ..., t^{D-1})`. -/
def momentVec (D : ℕ) (t : ℝ) : Fin D → ℝ :=
  fun i => t ^ (i : ℕ)

/-- Polynomial associated to a vector `w : Fin D → ℝ`: `∑ i, w i * X^i`. -/
noncomputable def vecPoly {D : ℕ} (w : Fin D → ℝ) : Polynomial ℝ :=
  ∑ i : Fin D, Polynomial.C (w i) * Polynomial.X ^ (i : ℕ)

lemma vecPoly_eval {D : ℕ} (w : Fin D → ℝ) (t : ℝ) :
    (vecPoly w).eval t = dotFin w (momentVec D t) := by
  simp [vecPoly, dotFin, momentVec, Polynomial.eval_finsetSum]

lemma vecPoly_coeff {D : ℕ} (w : Fin D → ℝ) (i : Fin D) :
    (vecPoly w).coeff (i : ℕ) = w i := by
  simp only [vecPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Fin.val_inj.ne.mpr hji.symm]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

lemma vecPoly_ne_zero {D : ℕ} {w : Fin D → ℝ} (hw : w ≠ 0) : vecPoly w ≠ 0 := by
  intro h0
  apply hw
  funext i
  have := congrArg (fun p : Polynomial ℝ => p.coeff (i : ℕ)) h0
  rw [vecPoly_coeff, Polynomial.coeff_zero] at this
  exact this

/-- For any finite set of nonzero vectors in `Fin D → ℝ`, there exists `u : Fin D → ℝ`
whose dot product with every vector in the set is nonzero. -/
lemma exists_dot_ne_zero {D : ℕ} (W : Finset (Fin D → ℝ)) (hW : ∀ w ∈ W, w ≠ 0) :
    ∃ u : Fin D → ℝ, ∀ w ∈ W, dotFin w u ≠ 0 := by
  classical
  let bad : Finset ℝ := W.biUnion (fun w => (vecPoly w).roots.toFinset)
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t ∉ bad := by
    have hinf : (Set.univ : Set ℝ).Infinite := Set.infinite_univ
    obtain ⟨t, _, ht⟩ := (hinf.sdiff bad.finite_toSet).nonempty
    exact ⟨t, ht⟩
  refine ⟨momentVec D t, fun w hw hdot => ?_⟩
  have hne : vecPoly w ≠ 0 := vecPoly_ne_zero (hW w hw)
  have hroot : Polynomial.IsRoot (vecPoly w) t := by
    rw [Polynomial.IsRoot, vecPoly_eval, hdot]
  have hmem : t ∈ bad := by
    rw [Finset.mem_biUnion]
    exact ⟨w, hw, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr hroot)⟩
  exact ht hmem

/-- Construct the linear map `x ↦ (dotFin u x, dotFin v x)` into `ℝ²`. -/
noncomputable def projMap {D : ℕ} (u v : Fin D → ℝ) : (Fin D → ℝ) →ₗ[ℝ] ℝ² where
  toFun x := WithLp.toLp 2 ![dotFin u x, dotFin v x]
  map_add' x y := by
    ext i
    fin_cases i <;> simp [dotFin, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    ext i
    fin_cases i <;> simp [dotFin, Finset.mul_sum, mul_left_comm]

lemma dotFin_sub_right {D : ℕ} (u x y : Fin D → ℝ) :
    dotFin u (x - y) = dotFin u x - dotFin u y := by
  simp [dotFin, mul_sub, Finset.sum_sub_distrib]

lemma dotFin_symm {D : ℕ} (u v : Fin D → ℝ) : dotFin u v = dotFin v u := by
  simp [dotFin, mul_comm]

lemma collinear_triple_iff_det {a b c : ℝ²} :
    Collinear ℝ ({a, b, c} : Set ℝ²) →
    (b 0 - a 0) * (c 1 - a 1) - (c 0 - a 0) * (b 1 - a 1) = 0 := by
  intro hcol
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
  obtain ⟨p₀, v, hv⟩ := hcol
  obtain ⟨ra, hra⟩ := hv a (by simp)
  obtain ⟨rb, hrb⟩ := hv b (by simp)
  obtain ⟨rc, hrc⟩ := hv c (by simp)
  have hba0 : b 0 - a 0 = (rb - ra) * v 0 := by
    rw [hrb, hra]; simp [vadd_eq_add]; ring
  have hba1 : b 1 - a 1 = (rb - ra) * v 1 := by
    rw [hrb, hra]; simp [vadd_eq_add]; ring
  have hca0 : c 0 - a 0 = (rc - ra) * v 0 := by
    rw [hrc, hra]; simp [vadd_eq_add]; ring
  have hca1 : c 1 - a 1 = (rc - ra) * v 1 := by
    rw [hrc, hra]; simp [vadd_eq_add]; ring
  rw [hba0, hba1, hca0, hca1]
  ring

lemma not_collinear_triple_of_ne_smul {D : ℕ} {a b c : Fin D → ℝ}
    (hnc : ¬ Collinear ℝ ({a, b, c} : Set (Fin D → ℝ)))
    {α β : ℝ} (hα : α ≠ 0) :
    α • (c - a) - β • (b - a) ≠ 0 := by
  intro h0
  apply hnc
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨a, b - a, ?_⟩
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with hxa | hxb | hxc
  · rw [hxa]; exact ⟨0, by simp⟩
  · rw [hxb]; exact ⟨1, by simp [vadd_eq_add]⟩
  · rw [hxc]
    refine ⟨β / α, ?_⟩
    have hca : α • (c - a) = β • (b - a) := sub_eq_zero.mp h0
    have h1 : c - a = (β / α) • (b - a) := by
      rw [div_eq_inv_mul, mul_smul, ← hca, inv_smul_smul₀ hα]
    rw [vadd_eq_add, ← h1]
    abel

/-- Generic linear projection `π : (Fin D → ℝ) →ₗ[ℝ] ℝ²` that is injective on `P`
and reflects collinearity of every triple in `P`. -/
theorem exists_generic_projection {D : ℕ} (P : Finset (Fin D → ℝ)) :
    ∃ π : (Fin D → ℝ) →ₗ[ℝ] ℝ²,
      (∀ p ∈ P, ∀ q ∈ P, π p = π q → p = q) ∧
      (∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P,
        Collinear ℝ ({π p, π q, π r} : Set ℝ²) → Collinear ℝ ({p, q, r} : Set (Fin D → ℝ))) := by
  classical
  -- Step 1: pick u avoiding all nonzero differences p - q
  let diffs : Finset (Fin D → ℝ) :=
    ((P ×ˢ P).filter (fun pq => pq.1 ≠ pq.2)).image (fun pq => pq.1 - pq.2)
  have hdiffs : ∀ w ∈ diffs, w ≠ 0 := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨⟨p, q⟩, hpq, rfl⟩
    have hne : p ≠ q := (Finset.mem_filter.mp hpq).2
    exact sub_ne_zero.mpr hne
  obtain ⟨u, hu⟩ := exists_dot_ne_zero diffs hdiffs
  have hu_ne : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → dotFin u (p - q) ≠ 0 := by
    intro p hp q hq hne
    rw [dotFin_symm]
    apply hu
    exact Finset.mem_image.mpr ⟨(p, q), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hne⟩, rfl⟩

  -- Step 2: pick v avoiding all w_{p,q,r} = dot(u, q-p)*(r-p) - dot(u, r-p)*(q-p)
  -- for non-collinear triples (p, q, r) in P
  let triples := (P ×ˢ (P ×ˢ P)).filter (fun t => ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set (Fin D → ℝ)))
  let wVec : (Fin D → ℝ) × ((Fin D → ℝ) × (Fin D → ℝ)) → (Fin D → ℝ) :=
    fun t => (dotFin u (t.2.1 - t.1)) • (t.2.2 - t.1) - (dotFin u (t.2.2 - t.1)) • (t.2.1 - t.1)
  let W2 : Finset (Fin D → ℝ) := triples.image wVec
  have hW2 : ∀ w ∈ W2, w ≠ 0 := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨⟨p, q, r⟩, ht, rfl⟩
    rw [Finset.mem_filter] at ht
    rcases ht with ⟨hmem, hnc⟩
    rcases Finset.mem_product.mp hmem with ⟨hp, hqr⟩
    rcases Finset.mem_product.mp hqr with ⟨hq, hr⟩
    have hpq : q ≠ p := by
      intro hqp
      apply hnc
      rw [hqp]
      have hpair : ({p, p, r} : Set (Fin D → ℝ)) = {p, r} := by ext x; simp
      rw [hpair]
      exact collinear_pair ℝ p r
    exact not_collinear_triple_of_ne_smul hnc (hu_ne q hq p hp hpq)
  obtain ⟨v, hv⟩ := exists_dot_ne_zero W2 hW2

  refine ⟨projMap u v, ?_, ?_⟩
  · intro p hp q hq heq
    by_contra hne
    have h0 : (projMap u v p) 0 = (projMap u v q) 0 := congrArg (fun z : ℝ² => z 0) heq
    simp only [projMap, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
      Matrix.cons_val_zero] at h0
    have hsub : dotFin u (p - q) = 0 := by
      rw [dotFin_sub_right, h0, sub_self]
    exact hu_ne p hp q hq hne hsub
  · intro p hp q hq r hr hcol
    by_contra hnc
    have hdet := collinear_triple_iff_det hcol
    have hmem : wVec (p, q, r) ∈ W2 := by
      refine Finset.mem_image.mpr ⟨(p, q, r), ?_, rfl⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hp, Finset.mem_product.mpr ⟨hq, hr⟩⟩, hnc⟩
    have hdot_ne : dotFin (wVec (p, q, r)) v ≠ 0 := hv _ hmem
    apply hdot_ne
    have hcalc : dotFin (wVec (p, q, r)) v =
        (dotFin u q - dotFin u p) * (dotFin v r - dotFin v p) -
        (dotFin u r - dotFin u p) * (dotFin v q - dotFin v p) := by
      simp only [wVec, dotFin, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      simp only [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hsum_sub' : ∀ (a b c : Fin D → ℝ),
          ∑ i : Fin D, c i * (a i - b i) = (∑ i, c i * a i) - (∑ i, c i * b i) := by
        intro a b c; simp [mul_sub, Finset.sum_sub_distrib]
      have hcomm : ∀ a b : Fin D → ℝ, (∑ i : Fin D, a i * b i) = ∑ i : Fin D, b i * a i :=
        fun a b => Finset.sum_congr rfl (fun i _ => mul_comm _ _)
      rw [hsum_sub', hsum_sub', hcomm r v, hcomm p v, hcomm q v]
      ring
    rw [hcalc]
    simpa [projMap] using hdet

/-- Collinearity of any set follows from collinearity of all its triples. -/
lemma collinear_of_triple_collinear {V : Type*} [AddCommGroup V] [Module ℝ V]
    {A : Set V} (h : ∀ p ∈ A, ∀ q ∈ A, ∀ r ∈ A, Collinear ℝ ({p, q, r} : Set V)) :
    Collinear ℝ A := by
  by_cases hsub : A.Subsingleton
  · rw [collinear_iff_exists_forall_eq_smul_vadd]
    rcases A.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
    · exact ⟨0, 0, by simp⟩
    · exact ⟨p, 0, fun x hx => ⟨0, by simp [hsub hx hp]⟩⟩
  · rw [Set.not_subsingleton_iff] at hsub
    obtain ⟨p, hp, q, hq, hpq⟩ := hsub
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨p, q - p, fun r hr => ?_⟩
    have h3 := h p hp q hq r hr
    rw [collinear_iff_exists_forall_eq_smul_vadd] at h3
    obtain ⟨x₀, v, hv⟩ := h3
    obtain ⟨tp, htp⟩ := hv p (by simp)
    obtain ⟨tq, htq⟩ := hv q (by simp)
    obtain ⟨tr, htr⟩ := hv r (by simp)
    have hdiff : tq - tp ≠ 0 := by
      intro hz
      have htqp : tq = tp := sub_eq_zero.mp hz
      apply hpq
      rw [htp, htq, htqp]
    refine ⟨(tr - tp) / (tq - tp), ?_⟩
    have hqp : q - p = (tq - tp) • v := by
      rw [htq, htp, vadd_eq_add, vadd_eq_add]
      rw [sub_smul]
      abel
    have hrp : r - p = (tr - tp) • v := by
      rw [htr, htp, vadd_eq_add, vadd_eq_add]
      rw [sub_smul]
      abel
    rw [vadd_eq_add, hqp, smul_smul, div_mul_cancel₀ _ hdiff, ← hrp]
    abel

lemma mem_affineSpan_pair_iff_line {V : Type*} [AddCommGroup V] [Module ℝ V]
    {p q x : V} :
    x ∈ affineSpan ℝ ({p, q} : Set V) ↔ ∃ t : ℝ, x = t • (q - p) + p := by
  constructor
  · intro hx
    have hle : affineSpan ℝ ({p, q} : Set V) ≤
        AffineSubspace.mk' p (Submodule.span ℝ {q - p}) := by
      rw [affineSpan_le]
      intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with hy1 | hy2
      · rw [hy1]; exact AffineSubspace.self_mem_mk' p _
      · rw [hy2, SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub]
        exact Submodule.subset_span (Set.mem_singleton _)
    have hx' := hle hx
    rw [AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_singleton] at hx'
    obtain ⟨t, ht⟩ := hx'
    exact ⟨t, by rw [ht]; abel⟩
  · rintro ⟨t, rfl⟩
    have h := AffineMap.lineMap_mem_affineSpan_pair t p q
    simpa [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] using h

lemma ncard_image_eq_of_injOn {α β : Type*} {f : α → β} {s : Set α}
    (hs : s.Finite) (hinj : Set.InjOn f s) : (f '' s).ncard = s.ncard := by
  classical
  have h1 : (f '' (hs.toFinset : Set α)) = ((hs.toFinset.image f : Finset β) : Set β) := by
    ext y; simp
  rw [← hs.coe_toFinset, h1, Set.ncard_coe_finset, Set.ncard_coe_finset]
  exact Finset.card_image_of_injOn (by simpa [hs.coe_toFinset] using hinj)

/-- If a linear map `π` is injective on `P` and reflects collinearity of triples in `P`,
then it preserves `NonCollinearFor m` and maps `k`-point lines injectively to `k`-point lines. -/
lemma projection_preserves_lines {D k : ℕ} (_hk : 2 ≤ k) (P : Finset (Fin D → ℝ))
    (hnc : NonCollinearFor (k + 1) (P : Set (Fin D → ℝ)))
    (π : (Fin D → ℝ) →ₗ[ℝ] ℝ²)
    (hinj : ∀ p ∈ P, ∀ q ∈ P, π p = π q → p = q)
    (hrefl : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P,
      Collinear ℝ ({π p, π q, π r} : Set ℝ²) → Collinear ℝ ({p, q, r} : Set (Fin D → ℝ))) :
    NonCollinearFor (k + 1) (π '' (P : Set (Fin D → ℝ))) ∧
    ∀ (Lset : Finset (AffineSubspace ℝ (Fin D → ℝ))),
      (∀ L ∈ Lset, (∃ p ∈ (P : Set (Fin D → ℝ)), ∃ q ∈ (P : Set (Fin D → ℝ)),
        p ≠ q ∧ L = affineSpan ℝ {p, q}) ∧
        ((L : Set (Fin D → ℝ)) ∩ (P : Set (Fin D → ℝ))).ncard = k) →
      Lset.card ≤ (linesWithPointsFor k (π '' (P : Set (Fin D → ℝ)))).ncard := by
  classical
  have hinjOn : Set.InjOn π (P : Set (Fin D → ℝ)) := fun p hp q hq h => hinj p hp q hq h
  constructor
  · -- NonCollinearFor (k + 1) on π '' P
    intro A hA hAfin hAcard hAcol
    let B : Set (Fin D → ℝ) := (P : Set (Fin D → ℝ)) ∩ π ⁻¹' A
    have hBsub : B ⊆ (P : Set (Fin D → ℝ)) := Set.inter_subset_left
    have hBfin : B.Finite := P.finite_toSet.subset hBsub
    have hπB : π '' B = A := by
      ext y
      constructor
      · rintro ⟨x, ⟨_, hxA⟩, rfl⟩; exact hxA
      · intro hyA
        rcases hA hyA with ⟨x, hxP, rfl⟩
        exact ⟨x, ⟨hxP, hyA⟩, rfl⟩
    have hBcard : B.ncard = k + 1 := by
      rw [← hAcard, ← hπB]
      exact (ncard_image_eq_of_injOn hBfin (hinjOn.mono hBsub)).symm
    have hBcol : Collinear ℝ B := by
      apply collinear_of_triple_collinear
      intro p hp q hq r hr
      apply hrefl p hp.1 q hq.1 r hr.1
      apply hAcol.subset
      intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl
      · exact hp.2
      · exact hq.2
      · exact hr.2
    exact hnc B hBsub hBfin hBcard hBcol
  · -- Injectivity of L ↦ L.map π.toAffineMap into linesWithPointsFor k (π '' P)
    intro Lset hLset
    let f : AffineSubspace ℝ (Fin D → ℝ) → AffineSubspace ℝ ℝ² :=
      fun L => L.map π.toAffineMap
    have hmap_inter : ∀ L ∈ Lset,
        ((f L : Set ℝ²) ∩ (π '' (P : Set (Fin D → ℝ)))) =
        π '' ((L : Set (Fin D → ℝ)) ∩ (P : Set (Fin D → ℝ))) := by
      intro L hL
      obtain ⟨⟨p, hpP, q, hqP, hpq, rfl⟩, _⟩ := hLset L hL
      ext y
      constructor
      · rintro ⟨hyL, ⟨r, hrP, rfl⟩⟩
        refine ⟨r, ⟨?_, hrP⟩, rfl⟩
        have hcolπ : Collinear ℝ ({π p, π q, π r} : Set ℝ²) := by
          have hmem : π r ∈ affineSpan ℝ ({π p, π q} : Set ℝ²) := by
            have hsp : f (affineSpan ℝ {p, q}) = affineSpan ℝ {π p, π q} := by
              simp [f, AffineSubspace.map_span]
            rwa [hsp] at hyL
          rw [mem_affineSpan_pair_iff_line] at hmem
          obtain ⟨t, ht⟩ := hmem
          rw [collinear_iff_exists_forall_eq_smul_vadd]
          refine ⟨π p, π q - π p, fun z hz => ?_⟩
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
          rcases hz with rfl | rfl | rfl
          · exact ⟨0, by simp⟩
          · exact ⟨1, by simp [vadd_eq_add]⟩
          · exact ⟨t, by rw [ht, vadd_eq_add]⟩
        have hcol : Collinear ℝ ({p, q, r} : Set (Fin D → ℝ)) := hrefl p hpP q hqP r hrP hcolπ
        rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
        obtain ⟨x₀, v, hv⟩ := hcol
        obtain ⟨tp, htp⟩ := hv p (by simp)
        obtain ⟨tq, htq⟩ := hv q (by simp)
        obtain ⟨tr, htr⟩ := hv r (by simp)
        have hdiff : tq - tp ≠ 0 := by
          intro hz
          apply hpq
          rw [htp, htq, sub_eq_zero.mp hz]
        change r ∈ affineSpan ℝ ({p, q} : Set (Fin D → ℝ))
        rw [mem_affineSpan_pair_iff_line]
        refine ⟨(tr - tp) / (tq - tp), ?_⟩
        rw [htp, htq, htr]
        simp only [vadd_eq_add]
        have h1 : tq • v + x₀ - (tp • v + x₀) = (tq - tp) • v := by rw [sub_smul]; abel
        rw [h1, smul_smul, div_mul_cancel₀ _ hdiff, sub_smul]
        abel
      · rintro ⟨r, ⟨hrL, hrP⟩, rfl⟩
        exact ⟨⟨r, hrL, rfl⟩, ⟨r, hrP, rfl⟩⟩

    have hmapsTo : ∀ L ∈ Lset, f L ∈ linesWithPointsFor k (π '' (P : Set (Fin D → ℝ))) := by
      intro L hL
      obtain ⟨⟨p, hpP, q, hqP, hpq, hLeq⟩, hcard⟩ := hLset L hL
      refine ⟨?_, ?_⟩
      · refine ⟨π p, ⟨p, hpP, rfl⟩, π q, ⟨q, hqP, rfl⟩, ?_, ?_⟩
        · intro heq; exact hpq (hinj p hpP q hqP heq)
        · rw [hLeq]
          simp [f, AffineSubspace.map_span]
      · rw [hmap_inter L hL,
          ncard_image_eq_of_injOn (P.finite_toSet.subset Set.inter_subset_right)
            (hinjOn.mono Set.inter_subset_right), hcard]

    have hfin_lines : (linesWithPointsFor k (π '' (P : Set (Fin D → ℝ)))).Finite := by
      have hPπfin : (π '' (P : Set (Fin D → ℝ))).Finite := P.finite_toSet.image π
      have hdet : { affineSpan ℝ {p, q} |
          (p ∈ π '' (P : Set (Fin D → ℝ))) (q ∈ π '' (P : Set (Fin D → ℝ))) (_ : p ≠ q) }.Finite := by
        refine ((hPπfin.prod hPπfin).image (fun pq : ℝ² × ℝ² => affineSpan ℝ ({pq.1, pq.2} : Set ℝ²))).subset ?_
        rintro L ⟨p, hp, q, hq, _, rfl⟩
        exact ⟨(p, q), ⟨hp, hq⟩, rfl⟩
      exact hdet.subset (fun L hL => hL.1)

    have hf_inj : Set.InjOn f (Lset : Set (AffineSubspace ℝ (Fin D → ℝ))) := by
      intro L1 hL1 L2 hL2 heq
      have hsub1 : (L1 : Set (Fin D → ℝ)) ∩ P = (L2 : Set (Fin D → ℝ)) ∩ P := by
        have h1 := hmap_inter L1 hL1
        have h2 := hmap_inter L2 hL2
        rw [heq] at h1
        have himg : π '' ((L1 : Set (Fin D → ℝ)) ∩ P) = π '' ((L2 : Set (Fin D → ℝ)) ∩ P) :=
          h1.symm.trans h2
        ext x
        constructor
        · intro hx
          have : π x ∈ π '' ((L2 : Set (Fin D → ℝ)) ∩ P) := by rw [← himg]; exact ⟨x, hx, rfl⟩
          rcases this with ⟨y, hy, hyx⟩
          have : y = x := hinj y hy.2 x hx.2 hyx
          rwa [← this]
        · intro hx
          have : π x ∈ π '' ((L1 : Set (Fin D → ℝ)) ∩ P) := by rw [himg]; exact ⟨x, hx, rfl⟩
          rcases this with ⟨y, hy, hyx⟩
          have : y = x := hinj y hy.2 x hx.2 hyx
          rwa [← this]
      obtain ⟨⟨p1, hp1P, q1, hq1P, hpq1, hL1eq⟩, _⟩ := hLset L1 hL1
      obtain ⟨⟨p2, hp2P, q2, hq2P, hpq2, hL2eq⟩, _⟩ := hLset L2 hL2
      have hp1L2 : p1 ∈ L2 := by
        have : p1 ∈ (L1 : Set (Fin D → ℝ)) ∩ P :=
          ⟨by rw [hL1eq]; exact subset_affineSpan ℝ _ (by simp), hp1P⟩
        rw [hsub1] at this
        exact this.1
      have hq1L2 : q1 ∈ L2 := by
        have : q1 ∈ (L1 : Set (Fin D → ℝ)) ∩ P :=
          ⟨by rw [hL1eq]; exact subset_affineSpan ℝ _ (by simp), hq1P⟩
        rw [hsub1] at this
        exact this.1
      have hp2L1 : p2 ∈ L1 := by
        have : p2 ∈ (L2 : Set (Fin D → ℝ)) ∩ P :=
          ⟨by rw [hL2eq]; exact subset_affineSpan ℝ _ (by simp), hp2P⟩
        rw [← hsub1] at this
        exact this.1
      have hq2L1 : q2 ∈ L1 := by
        have : q2 ∈ (L2 : Set (Fin D → ℝ)) ∩ P :=
          ⟨by rw [hL2eq]; exact subset_affineSpan ℝ _ (by simp), hq2P⟩
        rw [← hsub1] at this
        exact this.1
      apply le_antisymm
      · rw [hL1eq, affineSpan_le]
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl <;> assumption
      · rw [hL2eq, affineSpan_le]
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl <;> assumption

    calc Lset.card
        = (Lset.image f).card := (Finset.card_image_of_injOn hf_inj).symm
      _ = ((Lset.image f : Finset (AffineSubspace ℝ ℝ²)) : Set (AffineSubspace ℝ ℝ²)).ncard :=
          (Set.ncard_coe_finset (Lset.image f)).symm
      _ ≤ (linesWithPointsFor k (π '' (P : Set (Fin D → ℝ)))).ncard := by
          refine Set.ncard_le_ncard ?_ hfin_lines
          intro y hy
          rw [Finset.mem_coe, Finset.mem_image] at hy
          rcases hy with ⟨L, hL, rfl⟩
          exact hmapsTo L hL

/-- Helper: there exists a point in `ℝ²` outside any finite union of points and lines. -/
lemma exists_point_avoiding_lines (S : Finset ℝ²) :
    ∃ x : ℝ², x ∉ S ∧
      ∀ p ∈ S, ∀ q ∈ S, p ≠ q → x ∉ affineSpan ℝ ({p, q} : Set ℝ²) := by
  classical
  -- Use parabola curve c(t) = (t, t^2): each line ax + by + c = 0 (not all zero)
  -- meets the parabola in at most 2 points!
  let curve : ℝ → ℝ² := fun t => WithLp.toLp 2 ![t, t ^ 2]
  -- For each pair (p, q) with p ≠ q, consider polynomial:
  -- (q 0 - p 0) * (X^2 - p 1) - (q 1 - p 1) * (X - p 0)
  let pairPoly : ℝ² × ℝ² → Polynomial ℝ := fun pq =>
    Polynomial.C (pq.2 0 - pq.1 0) * (Polynomial.X ^ 2 - Polynomial.C (pq.1 1)) -
    Polynomial.C (pq.2 1 - pq.1 1) * (Polynomial.X - Polynomial.C (pq.1 0))
  let pairs := (S ×ˢ S).filter (fun pq => pq.1 ≠ pq.2)
  let bad1 : Finset ℝ := S.image (fun p => p 0)
  let bad2 : Finset ℝ := pairs.biUnion (fun pq => (pairPoly pq).roots.toFinset)
  let bad : Finset ℝ := bad1 ∪ bad2
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t ∉ bad := by
    obtain ⟨t, _, ht⟩ := ((Set.infinite_univ : (Set.univ : Set ℝ).Infinite).sdiff bad.finite_toSet).nonempty
    exact ⟨t, ht⟩
  refine ⟨curve t, ?_, ?_⟩
  · intro hxS
    have hmem : t ∈ bad1 := Finset.mem_image.mpr ⟨curve t, hxS, by simp [curve]⟩
    exact ht (Finset.mem_union_left _ hmem)
  · intro p hp q hq hpq hmem
    have hne : pairPoly (p, q) ≠ 0 := by
      intro h0
      have hc2 := congrArg (fun f : Polynomial ℝ => f.coeff 2) h0
      have hc1 := congrArg (fun f : Polynomial ℝ => f.coeff 1) h0
      simp only [pairPoly, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_C, Polynomial.coeff_X, Polynomial.coeff_zero] at hc2 hc1
      simp only [ite_true, OfNat.ofNat_ne_zero, ite_false, Nat.one_ne_zero,
        show (1 : ℕ) ≠ 2 by decide, sub_zero, mul_one, mul_zero, zero_sub, neg_eq_zero] at hc2 hc1
      apply hpq
      ext i
      fin_cases i
      · exact (sub_eq_zero.mp hc2).symm
      · exact (sub_eq_zero.mp hc1).symm
    have hcol : Collinear ℝ ({p, q, curve t} : Set ℝ²) := by
      rw [mem_affineSpan_pair_iff_line] at hmem
      obtain ⟨r, hr⟩ := hmem
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨p, q - p, fun z hz => ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp [vadd_eq_add]⟩
      · exact ⟨r, by rw [hr, vadd_eq_add]⟩
    have hdet := collinear_triple_iff_det hcol
    have hroot : Polynomial.IsRoot (pairPoly (p, q)) t := by
      rw [Polynomial.IsRoot]
      simp only [pairPoly, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      have hdet' : (q 0 - p 0) * (t ^ 2 - p 1) - (t - p 0) * (q 1 - p 1) = 0 := by
        simpa [curve] using hdet
      linarith
    have hbad : t ∈ bad2 := by
      rw [Finset.mem_biUnion]
      exact ⟨(p, q), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hpq⟩,
        Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr hroot)⟩
    exact ht (Finset.mem_union_right _ hbad)

/-- Add one general-position point to a finite planar set `S` without creating new
collinear `(k+1)`-tuples (for `k ≥ 2`) and without destroying any existing `k`-point lines. -/
lemma pad_planar_one {k : ℕ} (hk : 2 ≤ k) (S : Finset ℝ²)
    (hnc : NonCollinearFor (k + 1) (S : Set ℝ²)) :
    ∃ T : Finset ℝ², T.card = S.card + 1 ∧
      NonCollinearFor (k + 1) (T : Set ℝ²) ∧
      (linesWithPointsFor k (S : Set ℝ²)).ncard ≤ (linesWithPointsFor k (T : Set ℝ²)).ncard := by
  classical
  obtain ⟨x, hxS, hxLine⟩ := exists_point_avoiding_lines S
  refine ⟨insert x S, Finset.card_insert_of_notMem hxS, ?_, ?_⟩
  · -- NonCollinearFor (k + 1) on insert x S
    intro A hA hAfin hAcard hAcol
    by_cases hxA : x ∈ A
    · -- If x ∈ A, then since A.ncard = k + 1 ≥ 3, there are 2 distinct points p, q ∈ A \ {x} ⊆ S
      have hcard_diff : (A \ {x}).ncard = k := by
        rw [Set.ncard_sdiff_singleton_of_mem hxA, hAcard]; omega
      have htwo : 2 ≤ (A \ {x}).ncard := by omega
      obtain ⟨p, hp, q, hq, hpq⟩ : ∃ p ∈ A \ {x}, ∃ q ∈ A \ {x}, p ≠ q := by
        by_contra hsub
        push Not at hsub
        have hle : (A \ {x}).ncard ≤ 1 := by
          rcases (A \ {x}).eq_empty_or_nonempty with hem | ⟨a, ha⟩
          · simp [hem]
          · have heq : A \ {x} = {a} := Set.Subset.antisymm
              (fun b hb => hsub b hb a ha) (Set.singleton_subset_iff.mpr ha)
            rw [heq, Set.ncard_singleton]
        omega
      have hpS : p ∈ S := by
        have := hA hp.1
        simp only [Finset.coe_insert, Set.mem_insert_iff] at this
        exact this.resolve_left hp.2
      have hqS : q ∈ S := by
        have := hA hq.1
        simp only [Finset.coe_insert, Set.mem_insert_iff] at this
        exact this.resolve_left hq.2
      -- Since p, q, x ∈ A are collinear and p ≠ q, x ∈ affineSpan {p, q}
      have hx_span : x ∈ affineSpan ℝ ({p, q} : Set ℝ²) := by
        have h3 : Collinear ℝ ({p, q, x} : Set ℝ²) := by
          apply hAcol.subset
          intro y hy
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
          rcases hy with rfl | rfl | rfl
          · exact hp.1
          · exact hq.1
          · exact hxA
        rw [collinear_iff_exists_forall_eq_smul_vadd] at h3
        obtain ⟨x₀, v, hv⟩ := h3
        obtain ⟨tp, htp⟩ := hv p (by simp)
        obtain ⟨tq, htq⟩ := hv q (by simp)
        obtain ⟨tx, htx⟩ := hv x (by simp)
        have hdiff : tq - tp ≠ 0 := by
          intro hz; apply hpq; rw [htp, htq, sub_eq_zero.mp hz]
        rw [mem_affineSpan_pair_iff_line]
        refine ⟨(tx - tp) / (tq - tp), ?_⟩
        rw [htp, htq, htx]
        simp only [vadd_eq_add]
        have h1 : tq • v + x₀ - (tp • v + x₀) = (tq - tp) • v := by rw [sub_smul]; abel
        rw [h1, smul_smul, div_mul_cancel₀ _ hdiff, sub_smul]
        abel
      exact hxLine p hpS q hqS hpq hx_span
    · apply hnc A _ hAfin hAcard hAcol
      intro y hy
      have := hA hy
      simp only [Finset.coe_insert, Set.mem_insert_iff] at this
      exact this.resolve_left (fun h => hxA (h ▸ hy))
  · -- Existing k-point lines of S are still k-point lines of insert x S
    have hfinT : (linesWithPointsFor k ((insert x S : Finset ℝ²) : Set ℝ²)).Finite := by
      have hTfin : ((insert x S : Finset ℝ²) : Set ℝ²).Finite := Finset.finite_toSet _
      refine ((hTfin.prod hTfin).image (fun pq : ℝ² × ℝ² => affineSpan ℝ ({pq.1, pq.2} : Set ℝ²))).subset ?_
      rintro L ⟨⟨p, hp, q, hq, _, rfl⟩, _⟩
      exact ⟨(p, q), ⟨hp, hq⟩, rfl⟩
    apply Set.ncard_le_ncard _ hfinT
    rintro L ⟨⟨p, hpS, q, hqS, hpq, rfl⟩, hcard⟩
    refine ⟨⟨p, Finset.mem_insert_of_mem hpS, q, Finset.mem_insert_of_mem hqS, hpq, rfl⟩, ?_⟩
    have hEq : (↑(affineSpan ℝ ({p, q} : Set ℝ²)) ∩ ((insert x S : Finset ℝ²) : Set ℝ²)) =
        (↑(affineSpan ℝ ({p, q} : Set ℝ²)) ∩ (S : Set ℝ²)) := by
      ext y
      simp only [Set.mem_inter_iff, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe]
      constructor
      · rintro ⟨hyL, rfl | hyS⟩
        · exact absurd hyL (hxLine p hpS q hqS hpq)
        · exact ⟨hyL, hyS⟩
      · rintro ⟨hyL, hyS⟩
        exact ⟨hyL, Or.inr hyS⟩
    rw [hEq, hcard]

/-- Pad any finite planar set of size `≤ n` to exact size `n`. -/
lemma pad_planar_set {k n : ℕ} (hk : 2 ≤ k) (S : Finset ℝ²) (hle : S.card ≤ n)
    (hnc : NonCollinearFor (k + 1) (S : Set ℝ²)) :
    ∃ T : Finset ℝ², T.card = n ∧
      NonCollinearFor (k + 1) (T : Set ℝ²) ∧
      (linesWithPointsFor k (S : Set ℝ²)).ncard ≤ (linesWithPointsFor k (T : Set ℝ²)).ncard := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hle
  subst hm
  induction m with
  | zero => exact ⟨S, by simp, hnc, le_rfl⟩
  | succ m ih =>
    obtain ⟨T, hTcard, hTnc, hTle⟩ := ih (Nat.le_add_right _ _)
    obtain ⟨T', hT'card, hT'nc, hT'le⟩ := pad_planar_one hk T hTnc
    exact ⟨T', by omega, hT'nc, hTle.trans hT'le⟩

/-- The set of `k`-point line counts over `n`-point sets is bounded above (by `n^2`). -/
lemma bddAbove_lines_set (k n : ℕ) :
    BddAbove {((linesWithPointsFor k S).ncard) | (S : Set ℝ²)
      (_ : S.ncard = n) (_ : S.Finite) (_ : NonCollinearFor (k + 1) S)} := by
  refine ⟨n * n, ?_⟩
  rintro m ⟨S, hcard, hfin, _, rfl⟩
  have hsub : linesWithPointsFor k S ⊆
      (fun pq : ℝ² × ℝ² => affineSpan ℝ ({pq.1, pq.2} : Set ℝ²)) '' (S ×ˢ S) := by
    rintro L ⟨⟨p, hp, q, hq, _, rfl⟩, _⟩
    exact ⟨(p, q), ⟨hp, hq⟩, rfl⟩
  calc (linesWithPointsFor k S).ncard
      ≤ ((fun pq : ℝ² × ℝ² => affineSpan ℝ ({pq.1, pq.2} : Set ℝ²)) '' (S ×ˢ S)).ncard :=
        Set.ncard_le_ncard hsub ((hfin.prod hfin).image _)
    _ ≤ (S ×ˢ S).ncard := Set.ncard_image_le (hfin.prod hfin)
    _ = S.ncard * S.ncard := Set.ncard_prod
    _ = n * n := by rw [hcard]

end Erdos588
