module

public import Nilpotent.Maximal.SampledConvolution

/-!
# Variation
-/

@[expose] public section

/-! Finite variation in the manuscript.
The increasing enumeration of a subset is specified by its consecutive pairs.
The coefficient space may be any normed additive commutative group. -/

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

variable {ι κ E : Type*} [LinearOrder ι] [LinearOrder κ] [NormedAddCommGroup E]

/-- Consecutive pairs in the increasing enumeration of the selected times. -/
def variationEdges (U : Finset ι) : Finset (ι × ι) :=
  (U ×ˢ U).filter fun p => p.1 < p.2 ∧ ∀ t ∈ U, t ≤ p.1 ∨ p.2 ≤ t

theorem mem_variationEdges {U : Finset ι} {p : ι × ι} :
    p ∈ variationEdges U ↔
      p.1 ∈ U ∧ p.2 ∈ U ∧ p.1 < p.2 ∧ ∀ t ∈ U, t ≤ p.1 ∨ p.2 ≤ t := by
  simp only [variationEdges, mem_filter, mem_product, and_assoc]

/-- Two distinct increments cannot both use a stop in their half-open intervals. -/
theorem variationEdges_disjoint {U : Finset ι} {p q : ι × ι}
    (hp : p ∈ variationEdges U) (hq : q ∈ variationEdges U) (hne : p ≠ q) :
    p.2 ≤ q.1 ∨ q.2 ≤ p.1 := by
  obtain ⟨hp₁,hp₂,hp₃,hp₄⟩ := mem_variationEdges.mp hp
  obtain ⟨hq₁,hq₂,hq₃,hq₄⟩ := mem_variationEdges.mp hq
  by_contra! h
  have h₁ := (hp₄ _ hq₁).resolve_right h.1.not_ge
  have h₂ := (hq₄ _ hp₁).resolve_right h.2.not_ge
  have h₃ := (hp₄ _ hq₂).resolve_left h.2.not_ge
  have h₄ := (hq₄ _ hp₂).resolve_left h.1.not_ge
  exact hne (Prod.ext (le_antisymm h₂ h₁) (le_antisymm h₃ h₄))

theorem variationEdges_fst_inj (U : Finset ι) :
    Set.InjOn Prod.fst (variationEdges U : Set (ι × ι)) := by
  intro p hp q hq h
  by_contra hne
  rcases variationEdges_disjoint hp hq hne with h' | h'
  · exact (mem_variationEdges.mp hp).2.2.1.not_ge (h'.trans_eq h.symm)
  · exact (mem_variationEdges.mp hq).2.2.1.not_ge (h'.trans_eq h)

theorem variationEdges_snd_inj (U : Finset ι) :
    Set.InjOn Prod.snd (variationEdges U : Set (ι × ι)) := by
  intro p hp q hq h
  by_contra hne
  rcases variationEdges_disjoint hp hq hne with h' | h'
  · exact (mem_variationEdges.mp hq).2.2.1.not_ge (h.symm.trans_le h')
  · exact (mem_variationEdges.mp hp).2.2.1.not_ge (h.trans_le h')

def variationPeak (T : Finset ι) (a : ι → E) : ℝ :=
  (insert 0 (T.image fun t => ‖a t‖)).max' (insert_nonempty _ _)

def variationIncrements (r : ℝ) (U : Finset ι) (a : ι → E) : ℝ :=
  (∑ p ∈ variationEdges U, ‖a p.2 - a p.1‖ ^ r) ^ (1 / r)

def variationOsc (r : ℝ) (T : Finset ι) (a : ι → E) : ℝ :=
  T.powerset.sup' (powerset_nonempty _) fun U => variationIncrements r U a

/-- The maximum point norm plus the largest ℓʳ increment norm over all subsequences. -/
def finiteVariation (r : ℝ) (T : Finset ι) (a : ι → E) : ℝ :=
  variationPeak T a + variationOsc r T a

variable {r : ℝ} {T U : Finset ι} {B : ℝ}

omit [LinearOrder ι] in
theorem variationPeak_nonneg (T : Finset ι) (a : ι → E) : 0 ≤ variationPeak T a :=
  le_max' _ _ (mem_insert_self _ _)

omit [LinearOrder ι] in
theorem norm_le_variationPeak {t : ι} (ht : t ∈ T) (a : ι → E) :
    ‖a t‖ ≤ variationPeak T a :=
  le_max' (insert 0 (T.image fun t => ‖a t‖)) _ (mem_insert_of_mem (mem_image_of_mem _ ht))

omit [LinearOrder ι] in
theorem variationPeak_le {a : ι → E} (hB : 0 ≤ B) (h : ∀ t ∈ T, ‖a t‖ ≤ B) :
    variationPeak T a ≤ B := by
  apply max'_le
  intro x hx
  rcases mem_insert.mp hx with rfl | hx
  · exact hB
  · obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    exact h t ht

theorem variationIncrements_nonneg (r : ℝ) (U : Finset ι) (a : ι → E) :
    0 ≤ variationIncrements r U a :=
  Real.rpow_nonneg (sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) _

theorem variationIncrements_le_osc (hU : U ⊆ T) (r : ℝ) (a : ι → E) :
    variationIncrements r U a ≤ variationOsc r T a :=
  le_sup' (fun V => variationIncrements r V a) (mem_powerset.mpr hU)

theorem variationOsc_le {a : ι → E} (h : ∀ U ⊆ T, variationIncrements r U a ≤ B) :
    variationOsc r T a ≤ B :=
  sup'_le (powerset_nonempty T) (fun V => variationIncrements r V a) fun V hV => h V (mem_powerset.mp hV)

theorem variationOsc_attained (r : ℝ) (T : Finset ι) (a : ι → E) :
    ∃ U ⊆ T, variationIncrements r U a = variationOsc r T a := by
  obtain ⟨U,hU,he⟩ := exists_mem_eq_sup' (powerset_nonempty T)
    (fun V => variationIncrements r V a)
  exact ⟨U,mem_powerset.mp hU,he.symm⟩

theorem variationOsc_nonneg (r : ℝ) (T : Finset ι) (a : ι → E) : 0 ≤ variationOsc r T a :=
  (variationIncrements_nonneg r T a).trans (variationIncrements_le_osc (Subset.refl T) r a)

theorem finiteVariation_nonneg (r : ℝ) (T : Finset ι) (a : ι → E) :
    0 ≤ finiteVariation r T a :=
  add_nonneg (variationPeak_nonneg T a) (variationOsc_nonneg r T a)

theorem norm_le_finiteVariation {t : ι} (ht : t ∈ T) (r : ℝ) (a : ι → E) :
    ‖a t‖ ≤ finiteVariation r T a :=
  (norm_le_variationPeak ht a).trans (le_add_of_nonneg_right (variationOsc_nonneg r T a))

theorem variationIncrements_le (hU : U ⊆ T) (r : ℝ) (a : ι → E) :
    variationIncrements r U a ≤ finiteVariation r T a :=
  (variationIncrements_le_osc hU r a).trans (le_add_of_nonneg_left (variationPeak_nonneg T a))

@[simp] theorem finiteVariation_empty (hr : 0 < r) (a : ι → E) :
    finiteVariation r ∅ a = 0 := by
  simp [finiteVariation, variationPeak, variationOsc, variationIncrements, variationEdges,
    Real.zero_rpow (inv_ne_zero hr.ne')]

theorem finiteVariation_mono (hU : U ⊆ T) (r : ℝ) (a : ι → E) :
    finiteVariation r U a ≤ finiteVariation r T a := by
  apply add_le_add
  · exact variationPeak_le (variationPeak_nonneg T a)
      fun _ ht => norm_le_variationPeak (hU ht) a
  · exact variationOsc_le fun V hV => variationIncrements_le_osc (hV.trans hU) r a

theorem variationIncrements_add_le (hr : 1 ≤ r) (U : Finset ι) (a b : ι → E) :
    variationIncrements r U (a + b) ≤ variationIncrements r U a + variationIncrements r U b := by
  have hr₀ := zero_le_one.trans hr
  unfold variationIncrements
  refine le_trans ?_ (Real.Lp_add_le_of_nonneg (variationEdges U) hr
    (f := fun p => ‖a p.2 - a p.1‖) (g := fun p => ‖b p.2 - b p.1‖)
    (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _))
  apply Real.rpow_le_rpow (sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
    _ (div_nonneg zero_le_one hr₀)
  refine sum_le_sum fun p _ => Real.rpow_le_rpow (norm_nonneg _) ?_ hr₀
  rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm]
  exact norm_add_le _ _

theorem finiteVariation_add_le (hr : 1 ≤ r) (T : Finset ι) (a b : ι → E) :
    finiteVariation r T (a + b) ≤ finiteVariation r T a + finiteVariation r T b := by
  unfold finiteVariation
  rw [add_add_add_comm (variationPeak T a)]
  apply add_le_add
  · refine variationPeak_le (add_nonneg (variationPeak_nonneg _ _) (variationPeak_nonneg _ _))
      fun t ht => (norm_add_le _ _).trans ?_
    exact add_le_add (norm_le_variationPeak ht a) (norm_le_variationPeak ht b)
  · exact variationOsc_le fun V hV =>
      (variationIncrements_add_le hr V a b).trans
        (add_le_add (variationIncrements_le_osc hV r a) (variationIncrements_le_osc hV r b))

section Convexity

variable [NormedSpace ℝ E]

theorem variationIncrements_smul (hr : 0 < r) (U : Finset ι) (a : ι → E)
    {c : ℝ} (hc : 0 ≤ c) :
    variationIncrements r U (c • a) = c * variationIncrements r U a := by
  unfold variationIncrements
  simp only [Pi.smul_apply, ← smul_sub, norm_smul, Real.norm_of_nonneg hc,
    Real.mul_rpow hc (norm_nonneg _), ← mul_sum]
  rw [Real.mul_rpow (Real.rpow_nonneg hc _) (sum_nonneg fun _ _ =>
    Real.rpow_nonneg (norm_nonneg _) _), one_div, Real.rpow_rpow_inv hc hr.ne']

theorem finiteVariation_smul_le (hr : 0 < r) (T : Finset ι) (a : ι → E)
    {c : ℝ} (hc : 0 ≤ c) :
    finiteVariation r T (c • a) ≤ c * finiteVariation r T a := by
  unfold finiteVariation
  rw [mul_add]
  apply add_le_add
  · refine variationPeak_le (mul_nonneg hc (variationPeak_nonneg _ _)) fun t ht => ?_
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (norm_le_variationPeak ht a) hc
  · apply variationOsc_le
    intro V hV
    rw [variationIncrements_smul hr V a hc]
    exact mul_le_mul_of_nonneg_left (variationIncrements_le_osc hV r a) hc

theorem finiteVariation_convex (hr : 1 ≤ r) (T : Finset ι) :
    ConvexOn ℝ Set.univ (finiteVariation r T : (ι → E) → ℝ) := by
  refine ⟨convex_univ, ?_⟩
  intro a _ b _ u v hu hv _
  have hr₀ := zero_lt_one.trans_le hr
  exact (finiteVariation_add_le hr T (u • a) (v • b)).trans
    (add_le_add (finiteVariation_smul_le hr₀ T a hu) (finiteVariation_smul_le hr₀ T b hv))

/-- Jensen's inequality, with arbitrary nonnegative total weight including zero. -/
theorem finiteVariation_jensen {Ω : Type*} (hr : 1 ≤ r) (T : Finset ι)
    (S : Finset Ω) (w : Ω → ℝ) (a : Ω → ι → E) (hw : ∀ ω ∈ S, 0 ≤ w ω) :
    finiteVariation r T (∑ ω ∈ S, w ω • a ω) ≤ ∑ ω ∈ S, w ω * finiteVariation r T (a ω) := by
  have hr₀ := zero_lt_one.trans_le hr
  induction S using Finset.induction_on with
  | empty =>
    simpa using finiteVariation_smul_le hr₀ T (0 : ι → E) (le_refl (0 : ℝ))
  | @insert ω S hω ih =>
    rw [sum_insert hω, sum_insert hω]
    exact (finiteVariation_add_le hr T _ _).trans
      (add_le_add (finiteVariation_smul_le hr₀ T (a ω) (hw _ (mem_insert_self _ _)))
        (ih fun i hi => hw i (mem_insert_of_mem hi)))

end Convexity

section SquareFunction

/-- On a finite counting space the ℓʳ norm decreases from r = 2 onwards. -/
theorem variationLp_le_sqrt {I : Type*} (hr : 2 ≤ r)
    (S : Finset I) (f : I → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ i ∈ S, f i ^ r) ^ (1/r) ≤ Real.sqrt (∑ i ∈ S, (f i)^2) := by
  have hr₀ : 0 < r := by linarith
  have hr₂ : 1 ≤ r / 2 := by linarith
  have h (V : Finset I) :
      (∑ i ∈ V, f i ^ r) ≤ (∑ i ∈ V, (f i)^2) ^ (r / 2) := by
    induction V using Finset.induction_on with
    | empty => simp only [sum_empty]; exact Real.rpow_nonneg le_rfl _
    | @insert i V hi ih =>
      rw [sum_insert hi, sum_insert hi]
      refine (add_le_add ?_ ih).trans (Real.add_rpow_le_rpow_add (sq_nonneg _)
        (sum_nonneg fun _ _ => sq_nonneg _) hr₂)
      rw [← Real.rpow_natCast_mul (hf i)]
      norm_num [show 2 * (r / 2) = r by linarith]
  calc
    _ ≤ ((∑ i ∈ S, (f i)^2) ^ (r/2)) ^ (1/r) :=
      Real.rpow_le_rpow (sum_nonneg fun i _ => Real.rpow_nonneg (hf i) _) (h S)
        (div_nonneg zero_le_one hr₀.le)
    _ = _ := by
      rw [← Real.rpow_mul (sum_nonneg fun _ _ => sq_nonneg _), Real.sqrt_eq_rpow,
        show r / 2 * (1 / r) = 1 / 2 by field_simp]

theorem variationIncrements_le_two_mul_sqrt (hr : 2 ≤ r) (hU : U ⊆ T) (a : ι → E) :
    variationIncrements r U a ≤ 2 * Real.sqrt (∑ t ∈ T, ‖a t‖^2) := by
  have hEnd (e : ι × ι → ι) (hinj : Set.InjOn e (variationEdges U : Set (ι × ι)))
      (he : ∀ p ∈ variationEdges U, e p ∈ U) :
      (∑ p ∈ variationEdges U, ‖a (e p)‖ ^ r) ^ (1 / r) ≤ Real.sqrt (∑ t ∈ T, ‖a t‖^2) := by
    refine (variationLp_le_sqrt hr _ (fun p => ‖a (e p)‖) (fun _ => norm_nonneg _)).trans
      (Real.sqrt_le_sqrt ?_)
    rw [← sum_image (f := fun i => ‖a i‖^2) hinj]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
    intro i hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    exact hU (he _ hp)
  have hr₀ : 0 ≤ r := by linarith
  rw [two_mul]
  refine le_trans ?_ (add_le_add
    (hEnd Prod.snd (variationEdges_snd_inj U) (fun _ hp => (mem_variationEdges.mp hp).2.1))
    (hEnd Prod.fst (variationEdges_fst_inj U) (fun _ hp => (mem_variationEdges.mp hp).1)))
  refine le_trans ?_ (Real.Lp_add_le_of_nonneg (variationEdges U) (by linarith : 1 ≤ r)
    (f := fun p => ‖a p.2‖) (g := fun p => ‖a p.1‖)
    (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _))
  exact Real.rpow_le_rpow (sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
    (sum_le_sum fun p _ => Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le _ _) hr₀)
    (div_nonneg zero_le_one hr₀)

/-- The constant is independent of the number of times and the coefficient space. -/
theorem finiteVariation_le_three_mul_sqrt (hr : 2 ≤ r) (T : Finset ι) (a : ι → E) :
    finiteVariation r T a ≤ 3 * Real.sqrt (∑ t ∈ T, ‖a t‖^2) := by
  rw [show (3 : ℝ) = 1 + 2 by norm_num, add_mul, one_mul]
  apply add_le_add
  · apply variationPeak_le (Real.sqrt_nonneg _)
    intro t ht
    exact (Real.sqrt_sq (norm_nonneg (a t))).symm.trans_le
      (Real.sqrt_le_sqrt (single_le_sum (f := fun i => ‖a i‖^2) (fun _ _ => sq_nonneg _) ht))
  · exact variationOsc_le fun _ hU => variationIncrements_le_two_mul_sqrt hr hU a

end SquareFunction

section Reindex

variable {f : ι → κ}

theorem variationIncrements_reverse (hf : StrictAntiOn f (U : Set ι)) (r : ℝ) (a : κ → E) :
    variationIncrements r U (a ∘ f) = variationIncrements r (U.image f) a := by
  unfold variationIncrements
  congr 1
  refine sum_bij (fun p _ => (f p.2, f p.1)) ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨h₁,h₂,hl,hgap⟩ := mem_variationEdges.mp hp
    refine mem_variationEdges.mpr
      ⟨mem_image_of_mem _ h₂, mem_image_of_mem _ h₁, hf h₁ h₂ hl, ?_⟩
    intro z hz
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
    rcases hgap t ht with h | h
    · exact Or.inr ((hf.le_iff_ge h₁ ht).mpr h)
    · exact Or.inl ((hf.le_iff_ge ht h₂).mpr h)
  · intro p hp q hq he
    obtain ⟨hp₁,hp₂,_⟩ := mem_variationEdges.mp hp
    obtain ⟨hq₁,hq₂,_⟩ := mem_variationEdges.mp hq
    exact Prod.ext (hf.injOn hp₁ hq₁ (congrArg Prod.snd he))
      (hf.injOn hp₂ hq₂ (congrArg Prod.fst he))
  · rintro ⟨x,y⟩ h
    obtain ⟨hx,hy,hxy,hgap⟩ := mem_variationEdges.mp h
    change x ∈ U.image f at hx
    change y ∈ U.image f at hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    refine ⟨(i,j),mem_variationEdges.mpr ⟨hi,hj,(hf.lt_iff_gt hj hi).mp hxy,?_⟩,rfl⟩
    intro t ht
    rcases hgap (f t) (mem_image_of_mem f ht) with h | h
    · exact Or.inr ((hf.le_iff_ge ht hj).mp h)
    · exact Or.inl ((hf.le_iff_ge hi ht).mp h)
  · intro p _
    simp only [Function.comp_apply]
    rw [norm_sub_rev]

/-- Any strictly decreasing reindexing preserves variation on its image.
Only the order on the times in T matters. -/
theorem finiteVariation_reverse (hf : StrictAntiOn f (T : Set ι)) (r : ℝ) (a : κ → E) :
    finiteVariation r T (a ∘ f) = finiteVariation r (T.image f) a := by
  have hV (V : Finset ι) (hV : V ⊆ T) :
      variationIncrements r V (a ∘ f) = variationIncrements r (V.image f) a :=
    variationIncrements_reverse (hf.mono (coe_subset.mpr hV)) r a
  unfold finiteVariation
  congr 1
  · simp only [variationPeak, image_image, Function.comp_apply]
    rfl
  · apply le_antisymm
    · exact variationOsc_le fun V h => (hV V h).trans_le
        (variationIncrements_le_osc (image_subset_image h) r a)
    · apply variationOsc_le
      intro W hW
      obtain ⟨V,h,rfl⟩ := subset_image_iff.mp hW
      exact (hV V h).symm.trans_le (variationIncrements_le_osc h r _)

theorem finiteVariation_reindex (hf : StrictMonoOn f (T : Set ι)) (r : ℝ) (a : κ → E) :
    finiteVariation r T (a ∘ f) = finiteVariation r (T.image f) a := by
  let g : ι → κᵒᵈ := OrderDual.toDual ∘ f
  have hg : StrictAntiOn g (T : Set ι) := fun _ hx _ hy h => hf hx hy h
  have hd : StrictAntiOn OrderDual.ofDual (T.image g : Set κᵒᵈ) := fun _ _ _ _ h => h
  have h := (finiteVariation_reverse hg r (a ∘ OrderDual.ofDual)).trans
    (finiteVariation_reverse hd r a)
  rw [image_image] at h
  exact h

end Reindex

/-- There is a unique incoming increment at every selected time except the first. -/
theorem card_variationEdges (U : Finset ι) : (variationEdges U).card = U.card - 1 := by
  rcases U.eq_empty_or_nonempty with rfl | hU
  · simp [variationEdges]
  have himage : (variationEdges U).image Prod.snd = U.erase (U.min' hU) := by
    ext t
    constructor
    · intro ht
      obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
      obtain ⟨h₁,h₂,hl,_⟩ := mem_variationEdges.mp hp
      exact mem_erase.mpr ⟨((min'_le _ _ h₁).trans_lt hl).ne',h₂⟩
    · intro ht
      obtain ⟨hne,ht⟩ := mem_erase.mp ht
      let V := U.filter (· < t)
      have hV : V.Nonempty :=
        ⟨U.min' hU,mem_filter.mpr ⟨min'_mem _ _,(min'_le _ _ ht).lt_of_ne hne.symm⟩⟩
      obtain ⟨hv,hvt⟩ := mem_filter.mp (max'_mem V hV)
      refine mem_image.mpr ⟨(V.max' hV,t),mem_variationEdges.mpr ⟨hv,ht,hvt,?_⟩,rfl⟩
      intro z hz
      rcases lt_or_ge z t with h | h
      · exact Or.inl (le_max' V z (mem_filter.mpr ⟨hz,h⟩))
      · exact Or.inr h
  rw [← card_image_of_injOn (variationEdges_snd_inj U), himage, card_erase_of_mem (min'_mem _ _)]

theorem variationIncrements_rpow (hr : 0 < r) (U : Finset ι) (a : ι → E) :
    variationIncrements r U a ^ r = ∑ p ∈ variationEdges U, ‖a p.2 - a p.1‖ ^ r := by
  rw [variationIncrements, one_div]
  exact Real.rpow_inv_rpow (sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) hr.ne'

/-- For δ > 0, a subsequence with all increments at least δ has at most (Vᵣ/δ)ʳ jumps. -/
theorem finiteVariation_separated (hr : 0 < r) (hU : U ⊆ T) (a : ι → E)
    {δ : ℝ} (hδ : 0 ≤ δ) (hsep : ∀ p ∈ variationEdges U, δ ≤ ‖a p.2 - a p.1‖) :
    ((U.card - 1 : ℕ) : ℝ) * δ ^ r ≤ finiteVariation r T a ^ r := by
  calc
    _ = ∑ _ ∈ variationEdges U, δ ^ r := by simp [card_variationEdges]
    _ ≤ ∑ p ∈ variationEdges U, ‖a p.2 - a p.1‖ ^ r :=
      sum_le_sum fun p hp => Real.rpow_le_rpow hδ (hsep p hp) hr.le
    _ = variationIncrements r U a ^ r := (variationIncrements_rpow hr U a).symm
    _ ≤ _ := Real.rpow_le_rpow (variationIncrements_nonneg _ _ _)
      (variationIncrements_le hU r a) hr.le

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

section ConditionalMeans

variable {Ω : Type*} [Fintype Ω]

private theorem weighted_conditional_norm_le (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (q : Ω → Ω) (f g : Ω → ℂ) (d : Ω → ℝ) (hd : ∀ ω, 0 ≤ d ω)
    (hf : ∀ a b, q a = q b → f a = f b)
    (hConst : ∀ a b, q a = q b → d a = d b)
    (hMean : ∀ a, (∑ b ∈ univ.filter (fun b => q b = a), (p b : ℂ)*f b) =
      ∑ b ∈ univ.filter (fun b => q b = a), (p b : ℂ)*g b) :
    (∑ b, p b*‖f b‖*d b) ≤ ∑ b, p b*‖g b‖*d b := by
  have hMaps (b : Ω) (_ : b ∈ univ) : q b ∈ univ := mem_univ _
  rw [← sum_fiberwise_of_maps_to hMaps (fun b => p b*‖f b‖*d b),
    ← sum_fiberwise_of_maps_to hMaps (fun b => p b*‖g b‖*d b)]
  apply sum_le_sum
  intro a _
  let V := univ.filter (fun b => q b = a)
  by_cases hV : V.Nonempty
  · obtain ⟨b,hb⟩ := hV
    have hz (c) (hc : c ∈ V) : q c = q b := (mem_filter.mp hc).2.trans (mem_filter.mp hb).2.symm
    have hf₀ : (∑ c ∈ V, (p c : ℂ)*f c) = (∑ c ∈ V, (p c : ℂ))*f b := by
      rw [sum_mul]
      exact sum_congr rfl (fun c hc => by rw [hf _ _ (hz c hc)])
    have hNorm : (∑ c ∈ V, p c)*‖f b‖ ≤ ∑ c ∈ V, p c*‖g c‖ := by
      have he := (congrArg norm ((hf₀.symm).trans (hMean a)))
      rw [norm_mul,← Complex.ofReal_sum,Complex.norm_real,Real.norm_of_nonneg (sum_nonneg fun c _ => hp c)] at he
      rw [he]
      exact (norm_sum_le _ _).trans_eq (sum_congr rfl fun c _ => by
        rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hp c)])
    change (∑ c ∈ V, p c*‖f c‖*d c) ≤ ∑ c ∈ V, p c*‖g c‖*d c
    calc
      _ = ((∑ c ∈ V, p c)*‖f b‖)*d b := by
        rw [sum_mul,sum_mul]
        exact sum_congr rfl (fun c hc => by rw [hf _ _ (hz c hc),hConst _ _ (hz c hc)])
      _ ≤ (∑ c ∈ V, p c*‖g c‖)*d b := mul_le_mul_of_nonneg_right hNorm (hd b)
      _ = _ := by
        rw [sum_mul]
        exact sum_congr rfl (fun c hc => by rw [hConst _ _ (hz c hc)])
  · have hz : V = ∅ := not_nonempty_iff_eq_empty.mp hV
    change (∑ c ∈ V, p c*‖f c‖*d c) ≤ ∑ c ∈ V, p c*‖g c‖*d c
    rw [hz,sum_empty,sum_empty]

end ConditionalMeans

def runningNorm {Ω : Type*} (X : ℕ → Ω → ℂ) : ℕ → Ω → ℝ
  | 0, _ => 0
  | j+1, ω => max (runningNorm X j ω) ‖X j ω‖

private theorem runningNorm_nonneg {Ω : Type*} (X : ℕ → Ω → ℂ) (j : ℕ) (ω : Ω) :
    0 ≤ runningNorm X j ω := by
  cases j with
  | zero => exact le_rfl
  | succ j => exact (norm_nonneg _).trans (le_max_right _ _)

private theorem runningNorm_increment {Ω : Type*} (X : ℕ → Ω → ℂ) (j : ℕ) (ω : Ω) :
    (runningNorm X (j+1) ω)^2-(runningNorm X j ω)^2 ≤
      2*‖X j ω‖*(runningNorm X (j+1) ω-runningNorm X j ω) := by
  change (max (runningNorm X j ω) ‖X j ω‖)^2-(runningNorm X j ω)^2 ≤ _
  by_cases h : ‖X j ω‖ ≤ runningNorm X j ω
  · rw [max_eq_left h,runningNorm,max_eq_left h,sub_self,sub_self,mul_zero]
  · rw [max_eq_right (le_of_not_ge h),runningNorm,max_eq_right (le_of_not_ge h)]
    nlinarith [sq_nonneg (‖X j ω‖-runningNorm X j ω)]

theorem finiteDoobTwo {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (q : ℕ → Ω → Ω) (X : ℕ → Ω → ℂ) (n : ℕ)
    (hNest : ∀ j a b, q j a = q j b → ∀ i ≤ j, q i a = q i b)
    (hAdapted : ∀ j a b, q j a = q j b → X j a = X j b)
    (hMean : ∀ j ≤ n, ∀ a, (∑ b ∈ univ.filter (fun b => q j b = a), (p b : ℂ)*X j b) =
      ∑ b ∈ univ.filter (fun b => q j b = a), (p b : ℂ)*X n b) :
    (∑ ω, p ω*(runningNorm X (n+1) ω)^2) ≤ 4*∑ ω, p ω*‖X n ω‖^2 := by
  let M := runningNorm X
  let d (j : ℕ) (ω : Ω) := M (j+1) ω-M j ω
  have hd j ω : 0 ≤ d j ω := sub_nonneg.mpr (le_max_left _ _)
  have hEq (j : ℕ) (a b : Ω) (h : q j a = q j b) (k : ℕ) (hk : k ≤ j+1) : M k a = M k b := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change max (M k a) ‖X k a‖ = max (M k b) ‖X k b‖
      rw [ih (by omega),hAdapted k a b (hNest j a b h k (by omega))]
  have hdEq j a b (h : q j a = q j b) : d j a = d j b := by
    unfold d
    rw [hEq j a b h (j+1) le_rfl,hEq j a b h j (Nat.le_succ j)]
  have hx (ω : Ω) (k : ℕ) : (M k ω)^2 ≤ ∑ j ∈ range k, 2*‖X j ω‖*d j ω := by
    induction k with
    | zero => simp [M,runningNorm]
    | succ k ih =>
      rw [sum_range_succ]
      linarith [runningNorm_increment X k ω]
  have hdSum (ω : Ω) (k : ℕ) : (∑ j ∈ range k, d j ω) = M k ω := by
    induction k with
    | zero => simp [M,runningNorm]
    | succ k ih => rw [sum_range_succ,ih]; unfold d; ring
  let E := ∑ ω, p ω*(M (n+1) ω)^2
  let F := ∑ ω, p ω*‖X n ω‖^2
  have hE : 0 ≤ E := sum_nonneg fun ω _ => mul_nonneg (hp ω) (sq_nonneg _)
  have hF : 0 ≤ F := sum_nonneg fun ω _ => mul_nonneg (hp ω) (sq_nonneg _)
  have hFirst : E ≤ 2*∑ ω, p ω*‖X n ω‖*M (n+1) ω := by
    calc
      _ ≤ ∑ ω, p ω*(∑ j ∈ range (n+1), 2*‖X j ω‖*d j ω) :=
        sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hx ω (n+1)) (hp ω)
      _ = 2*∑ j ∈ range (n+1), ∑ ω, p ω*‖X j ω‖*d j ω := by
        simp_rw [mul_sum]
        rw [sum_comm]
        apply sum_congr rfl fun j _ => sum_congr rfl fun ω _ => by ring
      _ ≤ 2*∑ j ∈ range (n+1), ∑ ω, p ω*‖X n ω‖*d j ω := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply sum_le_sum
        intro j hj
        exact weighted_conditional_norm_le p hp (q j) (X j) (X n) (d j) (hd j)
          (hAdapted j) (hdEq j) (hMean j (Nat.le_of_lt_succ (mem_range.mp hj)))
      _ = _ := by rw [sum_comm]; simp_rw [← mul_sum, hdSum]
  let a (ω : Ω) := Real.sqrt (p ω)*‖X n ω‖
  let b (ω : Ω) := Real.sqrt (p ω)*M (n+1) ω
  have hf₂ : (∑ ω, (a ω)^2) = F := by simp [a,F,mul_pow,Real.sq_sqrt (hp _)]
  have he₂ : (∑ ω, (b ω)^2) = E := by simp [b,E,mul_pow,Real.sq_sqrt (hp _)]
  have hCS : (∑ ω, p ω*‖X n ω‖*M (n+1) ω) ≤ Real.sqrt F*Real.sqrt E := by
    have h := Real.sum_mul_le_sqrt_mul_sqrt univ a b
    rw [hf₂,he₂] at h
    convert h using 1
    apply sum_congr rfl
    intro ω _
    unfold a b
    calc
      _ = (Real.sqrt (p ω))^2*‖X n ω‖*M (n+1) ω := by rw [Real.sq_sqrt (hp ω)]
      _ = _ := by ring
  have hBound := hFirst.trans (mul_le_mul_of_nonneg_left hCS (by norm_num : (0 : ℝ) ≤ 2))
  have hSE := Real.sq_sqrt hE
  have hSF := Real.sq_sqrt hF
  have hsE : 0 ≤ Real.sqrt E := Real.sqrt_nonneg _
  have hsF : 0 ≤ Real.sqrt F := Real.sqrt_nonneg _
  have hs : Real.sqrt E ≤ 2*Real.sqrt F := by
    by_contra! h
    nlinarith [mul_pos (show 0 < Real.sqrt E by linarith) (sub_pos.mpr h)]
  change E ≤ 4*F
  nlinarith [pow_le_pow_left₀ hsE hs 2]

end NilpotentActions
end

/-! Finite adaptive stopping for the variation estimate.
The argument proves the needed square estimate directly from the finite partition
means. The running maximum up through time j is `runningNorm X (j+1)`. -/

noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace NilpotentActions

variable {Ω : Type*} (X : ℕ → Ω → ℂ) (θ : ℝ)

/-- Most recent triggered stop by time j. The terminal time is handled separately. -/
def adaptiveStop : ℕ → Ω → ℕ
  | 0, _ => 0
  | j+1, ω =>
    if θ * runningNorm X (j+2) ω < ‖X (j+1) ω - X (adaptiveStop j ω) ω‖
    then j+1 else adaptiveStop j ω

/-- The size of the jump at time j, zero if no stop was triggered. -/
def adaptiveJump (j : ℕ) (ω : Ω) : ℝ :=
  ‖X (adaptiveStop X θ j ω) ω - X (adaptiveStop X θ (j-1) ω) ω‖

/-- Accumulated squared jumps, closing the last interval at n even without a trigger. -/
def adaptiveSquareCost (n : ℕ) (ω : Ω) : ℝ :=
  (∑ j ∈ range (n+1), adaptiveJump X θ j ω ^ 2) + ‖X n ω - X (adaptiveStop X θ n ω) ω‖^2

theorem adaptiveStop_le (j : ℕ) (ω : Ω) : adaptiveStop X θ j ω ≤ j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [adaptiveStop]
    split
    · exact le_rfl
    · exact ih.trans (Nat.le_succ _)

theorem adaptiveJump_sum_le (n : ℕ) (ω : Ω) :
    ∑ j ∈ range (n+1), adaptiveJump X θ j ω ^ 2 ≤ adaptiveSquareCost X θ n ω :=
  le_add_of_nonneg_right (sq_nonneg _)

theorem adaptiveSquareCost_nonneg (n : ℕ) (ω : Ω) : 0 ≤ adaptiveSquareCost X θ n ω :=
  (sum_nonneg fun _ _ => sq_nonneg _).trans (adaptiveJump_sum_le X θ n ω)

@[simp] theorem adaptiveSquareCost_zero (ω : Ω) : adaptiveSquareCost X θ 0 ω = 0 := by
  simp [adaptiveSquareCost, adaptiveJump, adaptiveStop]

theorem adaptiveSquareCost_step (j : ℕ) (ω : Ω) :
    adaptiveSquareCost X θ (j+1) ω - adaptiveSquareCost X θ j ω =
    ‖X (j+1) ω - X (adaptiveStop X θ j ω) ω‖^2 -
      ‖X j ω - X (adaptiveStop X θ j ω) ω‖^2 := by
  unfold adaptiveSquareCost
  have hJump : adaptiveJump X θ (j+1) ω =
      ‖X (adaptiveStop X θ (j+1) ω) ω - X (adaptiveStop X θ j ω) ω‖ := rfl
  rw [sum_range_succ, hJump, adaptiveStop]
  split <;> simp only [sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] <;> ring

/-- Values of the path through time j determine the last stop and its value. -/
theorem adaptiveStop_prefix {a b : Ω} {j : ℕ} (h : ∀ i ≤ j, X i a = X i b) :
    adaptiveStop X θ j a = adaptiveStop X θ j b ∧
    X (adaptiveStop X θ j a) a = X (adaptiveStop X θ j b) b := by
  have hM (i : ℕ) (hi : i ≤ j+1) : runningNorm X i a = runningNorm X i b := by
    induction i with
    | zero => rfl
    | succ i ih => rw [runningNorm, runningNorm, ih (by omega), h i (by omega)]
  have hS (i : ℕ) (hi : i ≤ j) : adaptiveStop X θ i a = adaptiveStop X θ i b := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [adaptiveStop, adaptiveStop, ih (by omega), h _ ((adaptiveStop_le X θ i b).trans (by omega)),
        h (i+1) hi, hM (i+2) (by omega)]
  refine ⟨hS j le_rfl, ?_⟩
  rw [hS j le_rfl, h _ (adaptiveStop_le X θ j b)]

section ConditionalMeans

variable [Fintype Ω]

/-- Testing a partition mean against a function constant on each atom. -/
private theorem adaptive_mean_test (p : Ω → ℝ) (q : Ω → Ω) (f g Y : Ω → ℂ)
    (hY : ∀ a b, q a = q b → Y a = Y b)
    (hMean : ∀ a, (∑ b ∈ univ.filter (fun b => q b = a), (p b : ℂ) * f b) =
      ∑ b ∈ univ.filter (fun b => q b = a), (p b : ℂ) * g b) :
    (∑ ω, p ω * (f ω * conj (Y ω)).re) = ∑ ω, p ω * (g ω * conj (Y ω)).re := by
  have hMap (a : Ω) (_ : a ∈ univ) : q a ∈ univ := mem_univ _
  have he : (∑ ω, (p ω : ℂ) * f ω * conj (Y ω)) =
      ∑ ω, (p ω : ℂ) * g ω * conj (Y ω) := by
    rw [← sum_fiberwise_of_maps_to hMap, ← sum_fiberwise_of_maps_to hMap
      (fun ω => (p ω : ℂ) * g ω * conj (Y ω))]
    refine sum_congr rfl fun a _ => ?_
    let U := univ.filter (fun b => q b = a)
    rcases U.eq_empty_or_nonempty with hU | ⟨c,hc⟩
    · unfold U at hU
      rw [hU, sum_empty, sum_empty]
    have hC (v : Ω → ℂ) : (∑ ω ∈ U, (p ω : ℂ) * v ω * conj (Y ω)) =
        (∑ ω ∈ U, (p ω : ℂ) * v ω) * conj (Y c) := by
      rw [sum_mul]
      exact sum_congr rfl (fun ω hω => by
        rw [hY ω c ((mem_filter.mp hω).2.trans (mem_filter.mp hc).2.symm)])
    rw [hC f, hC g, hMean a]
  simpa only [Complex.re_sum, mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] using congrArg Complex.re he

/-- The weighted accumulated cost equals the gain of the terminal second moment
over the initial second moment. No positivity of the weights is needed for this identity. -/
theorem adaptiveSquare_identity (p : Ω → ℝ) (q : ℕ → Ω → Ω) (n : ℕ)
    (hNest : ∀ j a b, q j a = q j b → ∀ i ≤ j, q i a = q i b)
    (hAdapted : ∀ j a b, q j a = q j b → X j a = X j b)
    (hMean : ∀ j ≤ n, ∀ a, (∑ b ∈ univ.filter (fun b => q j b = a), (p b : ℂ)*X j b) =
      ∑ b ∈ univ.filter (fun b => q j b = a), (p b : ℂ)*X n b) :
    (∑ ω, p ω * adaptiveSquareCost X θ n ω) =
      (∑ ω, p ω * ‖X n ω‖^2) - ∑ ω, p ω * ‖X 0 ω‖^2 := by
  let E (j : ℕ) := ∑ ω, p ω * ‖X j ω‖^2
  let S (j : ℕ) := ∑ ω, p ω * adaptiveSquareCost X θ j ω
  have hStep (j : ℕ) (hj : j < n) : S (j+1) - S j = E (j+1) - E j := by
    let Y (ω : Ω) := X (adaptiveStop X θ j ω) ω
    have hY (i : ℕ) (hi : j ≤ i) (a b : Ω) (h : q i a = q i b) : Y a = Y b :=
      (adaptiveStop_prefix X θ (j := j) (fun l hl =>
        hAdapted l a b (hNest i a b h l (hl.trans hi)))).2
    let C (i : ℕ) := ∑ ω, p ω * (X i ω * conj (Y ω)).re
    have hC (i : ℕ) (hi : j ≤ i) (hin : i ≤ n) : C i = C n :=
      adaptive_mean_test p (q i) (X i) (X n) Y (hY i hi) (hMean i hin)
    calc
      _ = (E (j+1) - E j) - 2 * (C (j+1) - C j) := by
        unfold S E C
        simp only [← sum_sub_distrib, mul_sum]
        refine sum_congr rfl fun ω _ => ?_
        rw [← mul_sub, adaptiveSquareCost_step]
        simp only [Y, Complex.sq_norm, Complex.normSq_sub]
        ring
      _ = _ := by rw [hC (j+1) (Nat.le_succ _) hj, hC j le_rfl hj.le, sub_self, mul_zero, sub_zero]
  have hAll (j : ℕ) (hj : j ≤ n) : S j = E j - E 0 := by
    induction j with
    | zero => simp [S]
    | succ j ih => linarith [hStep j hj, ih (Nat.le_of_succ_le hj)]
  exact hAll n le_rfl

/-- The stopping estimate holds for every threshold, in particular θ = 2⁻ᵏ
with k ≥ 1. The weights may have arbitrary nonnegative total mass. -/
theorem adaptiveSquare (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (q : ℕ → Ω → Ω) (n : ℕ)
    (hNest : ∀ j a b, q j a = q j b → ∀ i ≤ j, q i a = q i b)
    (hAdapted : ∀ j a b, q j a = q j b → X j a = X j b)
    (hMean : ∀ j ≤ n, ∀ a, (∑ b ∈ univ.filter (fun b => q j b = a), (p b : ℂ)*X j b) =
      ∑ b ∈ univ.filter (fun b => q j b = a), (p b : ℂ)*X n b) :
    (∑ ω, p ω * adaptiveSquareCost X θ n ω) ≤ ∑ ω, p ω * ‖X n ω‖^2 := by
  rw [adaptiveSquare_identity X θ p q n hNest hAdapted hMean]
  exact sub_le_self _ (sum_nonneg fun ω _ => mul_nonneg (hp ω) (sq_nonneg _))

end ConditionalMeans

section Charge

theorem norm_le_runningNorm_succ (j : ℕ) (ω : Ω) : ‖X j ω‖ ≤ runningNorm X (j+1) ω :=
  le_max_right _ _

theorem runningNorm_mono (ω : Ω) : Monotone (fun j => runningNorm X j ω) :=
  monotone_nat_of_le_succ fun _ => le_max_left _ _

theorem runningNorm_nonneg' (j : ℕ) (ω : Ω) : 0 ≤ runningNorm X j ω :=
  runningNorm_mono X ω (Nat.zero_le j)

theorem adaptiveStop_stable (ω : Ω) {i j : ℕ} (hij : i ≤ j)
    (hi : adaptiveStop X θ j ω ≤ i) : adaptiveStop X θ j ω = adaptiveStop X θ i ω := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hij ih =>
    rw [adaptiveStop] at hi ⊢
    split
    · rename_i h
      rw [ite_eq_left h] at hi
      omega
    · rename_i h
      rw [ite_eq_right h] at hi
      exact ih hi

theorem adaptiveStop_close (hθ : 0 ≤ θ) (j : ℕ) (ω : Ω) :
    ‖X j ω - X (adaptiveStop X θ j ω) ω‖ ≤ θ * runningNorm X (j+1) ω := by
  have h := mul_nonneg hθ (runningNorm_nonneg' X (j+1) ω)
  cases j with
  | zero => simpa [adaptiveStop] using h
  | succ j =>
    rw [adaptiveStop]
    split
    · simpa using h
    · exact le_of_not_gt ‹_›

theorem runningNorm_stop_bound (hθ : 0 ≤ θ) (j : ℕ) (ω : Ω) :
    runningNorm X (j+1) ω ≤ runningNorm X (adaptiveStop X θ j ω + 1) ω +
      θ * runningNorm X (j+1) ω := by
  induction j with
  | zero => exact le_add_of_nonneg_right (mul_nonneg hθ (runningNorm_nonneg' X _ ω))
  | succ j ih =>
    have hM := runningNorm_mono X ω (Nat.le_succ (j+1))
    have hN := norm_le_norm_sub_add (X (j+1) ω) (X (adaptiveStop X θ (j+1) ω) ω)
    have hN' := hN.trans (add_le_add (adaptiveStop_close X θ hθ (j+1) ω)
      (norm_le_runningNorm_succ X _ ω))
    rw [add_comm (θ * _)] at hN'
    refine max_le ?_ hN'
    rw [adaptiveStop]
    split
    · exact hM.trans (le_add_of_nonneg_right (mul_nonneg hθ (runningNorm_nonneg' X _ ω)))
    · exact ih.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hM hθ))

theorem adaptiveStop_triggered {j : ℕ} {ω : Ω} (hj : 0 < adaptiveStop X θ j ω) :
    θ * runningNorm X (adaptiveStop X θ j ω + 1) ω < adaptiveJump X θ (adaptiveStop X θ j ω) ω := by
  generalize he : adaptiveStop X θ j ω = t at *
  have ht : adaptiveStop X θ t ω = t := by
    have hh := adaptiveStop_stable X θ ω (he.symm.trans_le (adaptiveStop_le X θ j ω)) he.le
    exact hh.symm.trans he
  cases t with
  | zero => omega
  | succ t =>
    rw [adaptiveJump, ht, Nat.add_sub_cancel]
    rw [adaptiveStop] at ht
    split at ht
    · assumption
    · have := adaptiveStop_le X θ t ω
      omega

/-- A dyadic increment at threshold θ charges a triggered stop in (i,j].
The last forced terminal interval plays no role in the charge. -/
theorem adaptiveStop_charge (hθ : 0 ≤ θ) (hθ' : θ ≤ 1/2) {i j : ℕ} (hij : i < j)
    (ω : Ω) (hl : 2 * θ * runningNorm X (j+1) ω < ‖X j ω - X i ω‖)
    (hu : ‖X j ω - X i ω‖ ≤ 4 * θ * runningNorm X (j+1) ω) :
    i < adaptiveStop X θ j ω ∧ adaptiveStop X θ j ω ≤ j ∧
      ‖X j ω - X i ω‖ ≤ 8 * adaptiveJump X θ (adaptiveStop X θ j ω) ω := by
  have hstop : i < adaptiveStop X θ j ω := by
    by_contra! hi
    have hj := adaptiveStop_close X θ hθ j ω
    rw [adaptiveStop_stable X θ ω hij.le hi] at hj
    have hi' := (adaptiveStop_close X θ hθ i ω).trans
      (mul_le_mul_of_nonneg_left (runningNorm_mono X ω (Nat.succ_le_succ hij.le)) hθ)
    have hb := norm_sub_le_of_le hj hi'
    rw [sub_sub_sub_cancel_right] at hb
    linarith
  refine ⟨hstop,adaptiveStop_le X θ j ω,?_⟩
  have hM := runningNorm_stop_bound X θ hθ j ω
  have hM' : runningNorm X (j+1) ω ≤ 2 * runningNorm X (adaptiveStop X θ j ω + 1) ω := by
    linarith [mul_le_mul_of_nonneg_right hθ' (runningNorm_nonneg' X (j+1) ω)]
  have hJ := adaptiveStop_triggered X θ (Nat.zero_lt_of_lt hstop)
  linarith [mul_le_mul_of_nonneg_left hM' hθ]

end Charge

end NilpotentActions
end

/-! A finite martingale variation estimate.
The finite argument derives the required case of Lépingle's inequality
from the stopping estimate and the martingale maximal inequality. -/

noncomputable section
open Finset
open scoped Classical

namespace NilpotentActions

/-- Choose the first dyadic threshold strictly below d/(2M) when d is positive. -/
def variationBin (d M : ℝ) : ℕ :=
  if h : ∃ k : ℕ, 2 * (1/2 : ℝ)^k * M < d then Nat.find h else 0

theorem variationBin_spec {d M : ℝ} (hd : 0 < d) (hM : d ≤ 2*M) :
    1 ≤ variationBin d M ∧ 2 * (1/2 : ℝ)^(variationBin d M) * M < d ∧
      d ≤ 4 * (1/2 : ℝ)^(variationBin d M) * M := by
  have hpos : 0 < 2*M := hd.trans_le hM
  have hex : ∃ k : ℕ, 2 * (1/2 : ℝ)^k * M < d := by
    obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (div_pos hd hpos) (by norm_num : (1/2 : ℝ) < 1)
    refine ⟨k, ?_⟩
    linarith only [(lt_div_iff₀ hpos).mp hk]
  rw [variationBin, dite_eq_left hex]
  have hmin := Nat.find_spec hex
  have hposk : 1 ≤ Nat.find hex := by
    by_contra! h
    rw [show Nat.find hex = 0 by omega, pow_zero, mul_one] at hmin
    exact hmin.not_ge hM
  refine ⟨hposk,hmin,?_⟩
  have hprev := le_of_not_gt (Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega))
  calc
    _ ≤ 2 * (1/2 : ℝ)^(Nat.find hex-1) * M := hprev
    _ = _ := by
      have he : (1/2 : ℝ)^(Nat.find hex) = (1/2 : ℝ)^(Nat.find hex-1) * (1/2) := by
        rw [← pow_succ, Nat.sub_add_cancel hposk]
      rw [he]
      ring

/-- The top endpoint d = 2M belongs to the first bin. -/
theorem variationBin_top {M : ℝ} (hM : 0 < M) : variationBin (2*M) M = 1 := by
  have hd : 0 < 2*M := by positivity
  refine le_antisymm ?_ (variationBin_spec hd le_rfl).1
  have h : 2 * (1/2 : ℝ)^1 * M < 2*M := by norm_num; linarith
  have hex : ∃ k : ℕ, 2 * (1/2 : ℝ)^k * M < 2*M := ⟨1,h⟩
  rw [variationBin, dite_eq_left hex]
  exact Nat.find_min' hex h

/-- The coefficient of the kth stopping cost is the kth power of this ratio. -/
def variationRatio (r : ℝ) : ℝ := (1/2 : ℝ) ^ (r-2)

def variationFactor (r : ℝ) : ℝ := 64 * (4 : ℝ) ^ (r-2)

/-- A constant for the squared L² estimate, uniform in the number of steps. -/
def martingaleVariationConstant (r : ℝ) : ℝ :=
  16 + 2 * variationFactor r * (1 - variationRatio r)⁻¹

variable {r : ℝ}

theorem variationRatio_nonneg (r : ℝ) : 0 ≤ variationRatio r :=
  Real.rpow_nonneg (by norm_num) _

theorem variationRatio_lt_one (hr : 2 < r) : variationRatio r < 1 :=
  Real.rpow_lt_one (by norm_num) (by norm_num) (sub_pos.mpr hr)

theorem variationFactor_nonneg (r : ℝ) : 0 ≤ variationFactor r :=
  mul_nonneg (by norm_num) (Real.rpow_nonneg (by norm_num) _)

theorem martingaleVariationConstant_pos (hr : 2 < r) : 0 < martingaleVariationConstant r :=
  add_pos_of_pos_of_nonneg (by norm_num) (mul_nonneg
    (mul_nonneg (by norm_num) (variationFactor_nonneg r))
    (inv_nonneg.mpr (sub_nonneg.mpr (variationRatio_lt_one hr).le)))

private theorem variation_split_power (hr : 2 < r) {d : ℝ} (hd : 0 ≤ d) :
    d ^ r = d ^ (r-2) * d^2 := by
  have h := Real.rpow_add_of_nonneg hd (sub_pos.mpr hr).le (by norm_num : (0:ℝ) ≤ 2)
  rw [sub_add_cancel, Real.rpow_two] at h
  exact h

private theorem variation_charge_power (hr : 2 < r) {d M J : ℝ} {k : ℕ}
    (hd : 0 ≤ d) (hM : 0 ≤ M) (hu : d ≤ 4 * (1/2 : ℝ)^k * M) (hJ : d ≤ 8 * J) :
    d ^ r ≤ M ^ (r-2) * variationFactor r * (variationRatio r ^ k * J^2) := by
  have hk : ((1/2 : ℝ) ^ k) ^ (r-2) = variationRatio r ^ k := by
    unfold variationRatio
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 1/2),
        ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 1/2), mul_comm (k : ℝ)]
  rw [variation_split_power hr hd]
  refine (mul_le_mul (Real.rpow_le_rpow hd hu (sub_pos.mpr hr).le)
    (pow_le_pow_left₀ hd hJ 2) (sq_nonneg _) (Real.rpow_nonneg (hd.trans hu) _)).trans_eq ?_
  rw [Real.mul_rpow (by positivity) hM, Real.mul_rpow (by norm_num) (by positivity), hk]
  unfold variationFactor
  ring

variable {Ω : Type*} (X : ℕ → Ω → ℂ)

def martingaleEdge (ω : Ω) (e : ℕ × ℕ) : ℝ := ‖X e.2 ω - X e.1 ω‖

def martingaleEdgeBin (ω : Ω) (e : ℕ × ℕ) : ℕ :=
  variationBin (martingaleEdge X ω e) (runningNorm X (e.2+1) ω)

/-- A single charged edge. The stop belongs to the half-open interval (i,j],
so two consecutive edges cannot charge the same stop within the same bin. -/
theorem martingaleEdge_charge (hr : 2 < r) (ω : Ω) {n k : ℕ} {e : ℕ × ℕ}
    (he : e.1 < e.2) (hn : e.2 ≤ n) (hd : 0 < martingaleEdge X ω e)
    (hk : martingaleEdgeBin X ω e = k) :
    let l := adaptiveStop X ((1/2 : ℝ)^k) e.2 ω
    e.1 < l ∧ l ≤ e.2 ∧ martingaleEdge X ω e ^ r ≤
      runningNorm X (n+1) ω ^ (r-2) * variationFactor r *
        (variationRatio r ^ k * adaptiveJump X ((1/2 : ℝ)^k) l ω ^ 2) := by
  have hM : martingaleEdge X ω e ≤ 2 * runningNorm X (e.2+1) ω := by
    rw [two_mul]
    exact norm_sub_le_of_le (norm_le_runningNorm_succ X e.2 ω)
      ((norm_le_runningNorm_succ X e.1 ω).trans (runningNorm_mono X ω
        (Nat.succ_le_succ he.le)))
  have hb := variationBin_spec hd hM
  unfold martingaleEdgeBin at hk
  rw [hk] at hb
  have hθ : 0 ≤ (1/2 : ℝ)^k := by positivity
  have hθ' : (1/2 : ℝ)^k ≤ 1/2 := by
    simpa only [pow_one] using
      pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num) hb.1
  obtain ⟨h₁,h₂,h₃⟩ := adaptiveStop_charge X _ hθ hθ' he ω hb.2.1 hb.2.2
  refine ⟨h₁,h₂,variation_charge_power hr hd.le (runningNorm_nonneg' X _ ω) ?_ h₃⟩
  exact hb.2.2.trans (mul_le_mul_of_nonneg_left
    (runningNorm_mono X ω (Nat.succ_le_succ hn)) (by positivity))

/-- The sum of the jumps charged by one bin is bounded by its stopping cost. -/
theorem martingaleEdge_sum_bin (hr : 2 < r) (ω : Ω) {n : ℕ} {U : Finset ℕ}
    (hU : U ⊆ range (n+1)) (k : ℕ) (B : Finset (ℕ × ℕ))
    (hB : ∀ e ∈ B, e ∈ variationEdges U ∧ 0 < martingaleEdge X ω e ∧
      martingaleEdgeBin X ω e = k) :
    (∑ e ∈ B, martingaleEdge X ω e ^ r) ≤ runningNorm X (n+1) ω ^ (r-2) *
      variationFactor r * (variationRatio r ^ k * adaptiveSquareCost X ((1/2 : ℝ)^k) n ω) := by
  let l (e : ℕ × ℕ) := adaptiveStop X ((1/2 : ℝ)^k) e.2 ω
  let J (t : ℕ) := adaptiveJump X ((1/2 : ℝ)^k) t ω
  let C := runningNorm X (n+1) ω ^ (r-2) * variationFactor r
  have hC : 0 ≤ C := mul_nonneg (Real.rpow_nonneg (runningNorm_nonneg' X _ _) _)
    (variationFactor_nonneg r)
  have hcharge (e : ℕ × ℕ) (he : e ∈ B) :
      e.1 < l e ∧ l e ≤ e.2 ∧ martingaleEdge X ω e ^ r ≤
        C * (variationRatio r ^ k * J (l e) ^ 2) := by
    obtain ⟨he',hd,hk⟩ := hB e he
    obtain ⟨_,h₂,hlt,_⟩ := mem_variationEdges.mp he'
    exact martingaleEdge_charge X hr ω hlt (Nat.le_of_lt_succ (mem_range.mp (hU h₂))) hd hk
  have hInj : Set.InjOn l (B : Set (ℕ × ℕ)) := by
    intro e he f hf h
    by_contra hne
    obtain ⟨he₁,he₂,_⟩ := hcharge e he
    obtain ⟨hf₁,hf₂,_⟩ := hcharge f hf
    rcases variationEdges_disjoint (hB e he).1 (hB f hf).1 hne with h' | h'
    · exact hf₁.not_ge (h.symm.trans_le (he₂.trans h'))
    · exact he₁.not_ge (h.trans_le (hf₂.trans h'))
  have hSub : B.image l ⊆ range (n+1) := by
    intro t ht
    obtain ⟨e,he,rfl⟩ := mem_image.mp ht
    exact mem_range.mpr ((hcharge _ he).2.1.trans_lt
      (mem_range.mp (hU (mem_variationEdges.mp (hB e he).1).2.1)))
  calc
    _ ≤ ∑ e ∈ B, C * (variationRatio r ^ k * J (l e) ^ 2) :=
      sum_le_sum fun e he => (hcharge _ he).2.2
    _ = C * (variationRatio r ^ k * ∑ t ∈ B.image l, J t ^ 2) := by
      rw [← mul_sum, ← mul_sum, sum_image hInj]
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => sq_nonneg _)).trans
        (adaptiveJump_sum_le X _ n ω)) (pow_nonneg (variationRatio_nonneg r) k)) hC

/-- All bins needed by any subsequence, chosen once for the whole finite sample space. -/
def martingaleBins [Fintype Ω] (n : ℕ) : Finset ℕ :=
  univ.biUnion fun ω => ((range (n+1)) ×ˢ range (n+1)).image (martingaleEdgeBin X ω)

def martingaleStoppingSum [Fintype Ω] (r : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ martingaleBins X n, variationRatio r ^ k * adaptiveSquareCost X ((1/2 : ℝ)^k) n ω

variable [Fintype Ω]

theorem martingaleStoppingSum_nonneg (r : ℝ) (n : ℕ) (ω : Ω) :
    0 ≤ martingaleStoppingSum X r n ω :=
  sum_nonneg fun k _ => mul_nonneg (pow_nonneg (variationRatio_nonneg r) k)
    (adaptiveSquareCost_nonneg X _ n ω)

/-- The power estimate on every subsequence with a right-hand side independent of it. -/
theorem martingaleIncrements_rpow (hr : 2 < r) (ω : Ω) {n : ℕ} {U : Finset ℕ}
    (hU : U ⊆ range (n+1)) :
    variationIncrements r U (fun j => X j ω) ^ r ≤
      runningNorm X (n+1) ω ^ (r-2) * variationFactor r * martingaleStoppingSum X r n ω := by
  let P := (variationEdges U).filter fun e => 0 < martingaleEdge X ω e
  have hr₀ : 0 < r := by linarith
  have hpos : (∑ e ∈ P, martingaleEdge X ω e ^ r) =
      ∑ e ∈ variationEdges U, martingaleEdge X ω e ^ r := by
    refine sum_filter_of_ne fun e _ hne => ?_
    by_contra! h
    exact hne (by rw [show martingaleEdge X ω e = 0 from le_antisymm h (norm_nonneg _),
      Real.zero_rpow hr₀.ne'])
  have hMap (e : ℕ × ℕ) (he : e ∈ P) : martingaleEdgeBin X ω e ∈ martingaleBins X n := by
    obtain ⟨h₁,h₂,_⟩ := mem_variationEdges.mp (mem_filter.mp he).1
    exact mem_biUnion.mpr ⟨ω,mem_univ ω,
      mem_image_of_mem _ (mem_product.mpr ⟨hU h₁,hU h₂⟩)⟩
  rw [variationIncrements_rpow hr₀]
  change (∑ e ∈ variationEdges U, martingaleEdge X ω e ^ r) ≤ _
  rw [← hpos, ← sum_fiberwise_of_maps_to hMap, martingaleStoppingSum, mul_sum]
  refine sum_le_sum fun k _ => martingaleEdge_sum_bin X hr ω hU k _ ?_
  intro e he
  obtain ⟨he,hk⟩ := mem_filter.mp he
  exact ⟨(mem_filter.mp he).1,(mem_filter.mp he).2,hk⟩

/-- For a large oscillation the factor osc^(r-2) cancels. This gives a direct
pointwise square bound and avoids exchanging a supremum with an expectation. -/
private theorem variation_square_from_power (hr : 2 < r) {D M A : ℝ}
    (hD : 0 ≤ D) (hM : 0 ≤ M) (hA : 0 ≤ A) (h : D ^ r ≤ M ^ (r-2) * A) :
    D^2 ≤ M^2 + A := by
  rcases le_or_gt D M with hd | hd
  · exact (pow_le_pow_left₀ hD hd 2).trans (le_add_of_nonneg_right hA)
  · rw [variation_split_power hr hD] at h
    have hp := Real.rpow_pos_of_pos (hM.trans_lt hd) (r-2)
    refine (le_of_mul_le_mul_left ?_ hp).trans (le_add_of_nonneg_left (sq_nonneg M))
    exact h.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hM hd.le
      (sub_pos.mpr hr).le) hA)

theorem martingaleVariation_pointwise (hr : 2 < r) (n : ℕ) (ω : Ω) :
    finiteVariation r (range (n+1)) (fun j => X j ω) ^ 2 ≤
      4 * runningNorm X (n+1) ω ^ 2 + 2 * variationFactor r * martingaleStoppingSum X r n ω := by
  let a (j : ℕ) := X j ω
  let T := range (n+1)
  let M := runningNorm X (n+1) ω
  have hM : 0 ≤ M := runningNorm_nonneg' X _ _
  have hpeak : variationPeak T a ≤ M := by
    apply variationPeak_le hM
    intro i hi
    exact (norm_le_runningNorm_succ X i ω).trans
      (runningNorm_mono X ω (Nat.succ_le_of_lt (mem_range.mp hi)))
  have hpow : variationOsc r T a ^ r ≤ M ^ (r-2) *
      (variationFactor r * martingaleStoppingSum X r n ω) := by
    obtain ⟨U,hU,he⟩ := variationOsc_attained r T a
    rw [← he, ← mul_assoc]
    exact martingaleIncrements_rpow X hr ω hU
  have hosc := variation_square_from_power hr (variationOsc_nonneg r T a) hM
    (mul_nonneg (variationFactor_nonneg r) (martingaleStoppingSum_nonneg X r n ω)) hpow
  change (variationPeak T a + variationOsc r T a)^2 ≤ 4*M^2 + _
  linarith only [sq_nonneg (variationPeak T a - variationOsc r T a),
    pow_le_pow_left₀ (variationPeak_nonneg T a) hpeak 2, hosc]

theorem martingaleStoppingSum_estimate (hr : 2 < r)
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (q : ℕ → Ω → Ω) (n : ℕ)
    (hNest : ∀ j a b, q j a = q j b → ∀ i ≤ j, q i a = q i b)
    (hAdapted : ∀ j a b, q j a = q j b → X j a = X j b)
    (hMean : ∀ j ≤ n, ∀ a, (∑ b ∈ univ.filter (fun b => q j b = a), (p b : ℂ)*X j b) =
      ∑ b ∈ univ.filter (fun b => q j b = a), (p b : ℂ)*X n b) :
    (∑ ω, p ω * martingaleStoppingSum X r n ω) ≤
      (1 - variationRatio r)⁻¹ * ∑ ω, p ω * ‖X n ω‖^2 := by
  have hw := variationRatio_nonneg r
  have hw' := variationRatio_lt_one hr
  have hGeom : (∑ k ∈ martingaleBins X n, variationRatio r ^ k) ≤
      (1 - variationRatio r)⁻¹ :=
    ((summable_geometric_of_lt_one hw hw').sum_le_tsum _ (fun k _ => pow_nonneg hw k)).trans_eq
      (tsum_geometric_of_lt_one hw hw')
  calc
    _ = ∑ k ∈ martingaleBins X n, variationRatio r ^ k *
        ∑ ω, p ω * adaptiveSquareCost X ((1/2 : ℝ)^k) n ω := by
      simp only [martingaleStoppingSum, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
    _ ≤ ∑ k ∈ martingaleBins X n, variationRatio r ^ k * ∑ ω, p ω * ‖X n ω‖^2 :=
      sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
        (adaptiveSquare X _ p hp q n hNest hAdapted hMean) (pow_nonneg hw k)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right hGeom (sum_nonneg fun ω _ => mul_nonneg (hp ω) (sq_nonneg _))

/-- Finite martingale variation for r > 2. The constant depends only on r.
The weights need not be normalized and the terminal variable is complex-valued. -/
theorem finiteMartingaleVariation (hr : 2 < r)
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (q : ℕ → Ω → Ω) (n : ℕ)
    (hNest : ∀ j a b, q j a = q j b → ∀ i ≤ j, q i a = q i b)
    (hAdapted : ∀ j a b, q j a = q j b → X j a = X j b)
    (hMean : ∀ j ≤ n, ∀ a, (∑ b ∈ univ.filter (fun b => q j b = a), (p b : ℂ)*X j b) =
      ∑ b ∈ univ.filter (fun b => q j b = a), (p b : ℂ)*X n b) :
    (∑ ω, p ω * finiteVariation r (range (n+1)) (fun j => X j ω) ^ 2) ≤
      martingaleVariationConstant r * ∑ ω, p ω * ‖X n ω‖^2 := by
  calc
    _ ≤ ∑ ω, p ω * (4 * runningNorm X (n+1) ω ^ 2 +
        2 * variationFactor r * martingaleStoppingSum X r n ω) :=
      sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
        (martingaleVariation_pointwise X hr n ω) (hp ω)
    _ = 4 * (∑ ω, p ω * runningNorm X (n+1) ω ^ 2) +
        2 * variationFactor r * ∑ ω, p ω * martingaleStoppingSum X r n ω := by
      simp only [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ 4 * (4 * ∑ ω, p ω * ‖X n ω‖^2) +
        2 * variationFactor r * ((1 - variationRatio r)⁻¹ * ∑ ω, p ω * ‖X n ω‖^2) :=
      add_le_add
        (mul_le_mul_of_nonneg_left (finiteDoobTwo p hp q X n hNest hAdapted hMean) (by norm_num))
        (mul_le_mul_of_nonneg_left
          (martingaleStoppingSum_estimate X hr p hp q n hNest hAdapted hMean)
          (mul_nonneg (by norm_num) (variationFactor_nonneg r)))
    _ = _ := by unfold martingaleVariationConstant; ring

end NilpotentActions
end

/-! Reverse martingale for the comparison walk.
For each fixed endpoint z the path space is already finite. We sum the
martingale estimates over the endpoints reachable from a finite output set.
Every argument applies to arbitrary finitely supported step probabilities. -/

noncomputable section
open Finset
open scoped Classical

namespace NilpotentActions

universe u

/-- A probability supported on a finite set of group elements. -/
structure WalkStep (G : Type u) where
  support : Finset G
  mass : G → ℝ
  nonneg : ∀ g ∈ support, 0 ≤ mass g
  total : (∑ g ∈ support, mass g) = 1

variable {G : Type u}

theorem WalkStep.support_nonempty (P : WalkStep G) : P.support.Nonempty := by
  by_contra! h
  have he := P.total
  rw [h, sum_empty] at he
  exact zero_ne_one he

def WalkStep.base (P : WalkStep G) : ↥P.support :=
  ⟨P.support_nonempty.choose,P.support_nonempty.choose_spec⟩

theorem WalkStep.weight_total (P : WalkStep G) :
    (∑ h : ↥P.support, P.mass h.val) = 1 := by
  rw [sum_coe_sort]
  exact P.total

variable (P : ℕ → WalkStep G)

/-- The first n increments, with the newest factor placed on the right in the tuple. -/
def WalkPath : ℕ → Type u
  | 0 => PUnit
  | n+1 => WalkPath n × ↥(P n).support

instance walkPathFintype : (n : ℕ) → Fintype (WalkPath P n)
  | 0 => inferInstanceAs (Fintype PUnit)
  | n+1 =>
    letI : Fintype (WalkPath P n) := walkPathFintype n
    inferInstanceAs (Fintype (WalkPath P n × ↥(P n).support))

theorem walkPath_sum {E : Type*} [AddCommMonoid E] (n : ℕ) (f : WalkPath P (n+1) → E) :
    (∑ w, f w) = ∑ h : ↥(P n).support, ∑ w : WalkPath P n, f (w,h) :=
  Fintype.sum_prod_type_right f

def walkWeight : ∀ n, WalkPath P n → ℝ
  | 0, _ => 1
  | n+1, w => (P n).mass w.2.val * walkWeight n w.1

theorem walkWeight_nonneg (n : ℕ) (w : WalkPath P n) : 0 ≤ walkWeight P n w := by
  induction n with
  | zero => exact zero_le_one
  | succ n ih => exact mul_nonneg ((P n).nonneg _ w.2.property) (ih w.1)

theorem walkWeight_total (n : ℕ) : (∑ w, walkWeight P n w) = 1 := by
  induction n with
  | zero =>
    change (∑ _ : PUnit, (1:ℝ)) = 1
    simp
  | succ n ih =>
    rw [walkPath_sum]
    simp only [walkWeight, ← mul_sum, ih, mul_one, WalkStep.weight_total]

/-- Erase the first i steps by replacing them with fixed values. The inverse
images are the tail atoms in the path space with fixed endpoint. -/
def walkTail : ∀ n, ℕ → WalkPath P n → WalkPath P n
  | 0, _, _ => PUnit.unit
  | n+1, i, w => (walkTail n i w.1, if n < i then (P n).base else w.2)

theorem walkTail_all (n : ℕ) {i : ℕ} (hi : n ≤ i) (w v : WalkPath P n) :
    walkTail P n i w = walkTail P n i v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [walkTail, walkTail, ite_eq_left (by omega : n < i), ite_eq_left (by omega : n < i),
      ih (by omega) w.1 v.1]

theorem walkTail_nested (n : ℕ) {i j : ℕ} (hij : i ≤ j) {w v : WalkPath P n}
    (h : walkTail P n i w = walkTail P n i v) : walkTail P n j w = walkTail P n j v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [walkTail, walkTail] at h ⊢
    have h₁ := ih (congrArg Prod.fst h)
    rw [h₁]
    by_cases hj : n < j
    · rw [ite_eq_left hj, ite_eq_left hj]
    · rw [ite_eq_right hj, ite_eq_right hj]
      rw [ite_eq_right (by omega : ¬n < i), ite_eq_right (by omega : ¬n < i)] at h
      rw [(Prod.mk.inj h).2]

variable [Group G]

/-- Product of the first i steps in a path of length n, newest multiplier on the left. -/
def walkPrefix : ∀ n, ℕ → WalkPath P n → G
  | 0, _, _ => 1
  | n+1, i, w =>
    if n < i then w.2.val * walkPrefix n i w.1 else walkPrefix n i w.1

def walkProduct (n : ℕ) (w : WalkPath P n) : G := walkPrefix P n n w

theorem walkPrefix_eq (n : ℕ) {i : ℕ} (hi : n ≤ i) (w : WalkPath P n) :
    walkPrefix P n i w = walkProduct P n w := by
  unfold walkProduct
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [walkPrefix, walkPrefix, ite_eq_left (by omega : n < i), ite_eq_left (by omega : n < n+1),
      ih (by omega : n ≤ i) w.1, ih (by omega : n ≤ n+1) w.1]

@[simp] theorem walkProduct_succ (n : ℕ) (w : WalkPath P n) (h : ↥(P n).support) :
    walkProduct P (n+1) (w,h) = h.val * walkProduct P n w := by
  change walkPrefix P (n+1) (n+1) (w,h) = _
  simp only [walkPrefix, ite_eq_left (Nat.lt_succ_self _), walkPrefix_eq P n (Nat.le_succ _)]

@[simp] theorem walkPrefix_zero (n : ℕ) (w : WalkPath P n) : walkPrefix P n 0 w = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [walkPrefix, ite_eq_right (Nat.not_lt_zero _), ih]

/-- R at n steps. The dyadic length 2ʲ corresponds to n = j+1. -/
def walkAverage (n : ℕ) (f : G → ℂ) (g : G) : ℂ :=
  ∑ w : WalkPath P n, (walkWeight P n w : ℂ) * f (walkProduct P n w * g)

/-- Adjoint with respect to counting measure on the group. -/
def walkAdjoint (n : ℕ) (f : G → ℂ) (g : G) : ℂ :=
  ∑ w : WalkPath P n, (walkWeight P n w : ℂ) * f ((walkProduct P n w)⁻¹ * g)

def walkComparison (n : ℕ) (f : G → ℂ) : G → ℂ :=
  walkAverage P n (walkAdjoint P n f)

@[simp] theorem walkAdjoint_zero (f : G → ℂ) (g : G) : walkAdjoint P 0 f g = f g := by
  change (∑ _ : PUnit, ((1:ℝ) : ℂ) * f ((1:G)⁻¹ * g)) = _
  simp

/-- Distribution of any prefix of the full walk. -/
theorem walkPrefix_average (n : ℕ) {i : ℕ} (hi : i ≤ n) (f : G → ℂ) (g : G) :
    (∑ w : WalkPath P n, (walkWeight P n w : ℂ) * f (walkPrefix P n i w * g)) =
      walkAverage P i f g := by
  induction n, hi using Nat.le_induction with
  | base => rfl
  | succ n hi ih =>
    rw [walkPath_sum]
    simp only [walkPrefix, ite_eq_right (not_lt.mpr hi), walkWeight, Complex.ofReal_mul, mul_assoc,
      ← mul_sum, ih, ← sum_mul, ← Complex.ofReal_sum, WalkStep.weight_total, Complex.ofReal_one, one_mul]

/-- Conditional mean at the ith point for a fixed endpoint z. -/
def walkConditional (n : ℕ) (f : G → ℂ) (z : G) (i : ℕ) (w : WalkPath P n) : ℂ :=
  walkAdjoint P i f (walkPrefix P n i w * ((walkProduct P n w)⁻¹ * z))

@[simp] theorem walkConditional_zero (n : ℕ) (f : G → ℂ) (z : G) (w : WalkPath P n) :
    walkConditional P n f z 0 w = f ((walkProduct P n w)⁻¹ * z) := by
  simp only [walkConditional, walkPrefix_zero, one_mul, walkAdjoint_zero]

@[simp] theorem walkConditional_end (n : ℕ) (f : G → ℂ) (z : G) (w : WalkPath P n) :
    walkConditional P n f z n w = walkAdjoint P n f z := by
  unfold walkConditional walkProduct
  rw [mul_inv_cancel_left]

theorem walkConditional_succ (n : ℕ) {i : ℕ} (hi : i ≤ n)
    (f : G → ℂ) (z : G) (w : WalkPath P n) (h : ↥(P n).support) :
    walkConditional P (n+1) f z i (w,h) = walkConditional P n f (h.val⁻¹*z) i w := by
  unfold walkConditional
  simp only [walkPrefix, ite_eq_right (not_lt.mpr hi), walkProduct_succ, mul_inv_rev, mul_assoc]

theorem walkConditional_adapted (n : ℕ) {i : ℕ} (hi : i ≤ n) (f : G → ℂ) (z : G)
    (w v : WalkPath P n) (he : walkTail P n i w = walkTail P n i v) :
    walkConditional P n f z i w = walkConditional P n f z i v := by
  induction n, hi using Nat.le_induction generalizing z with
  | base => rw [walkConditional_end, walkConditional_end]
  | succ n hi ih =>
    obtain ⟨w,h⟩ := w
    obtain ⟨v,k⟩ := v
    simp only [walkTail, ite_eq_right (not_lt.mpr hi)] at he
    change (walkTail P n i w, h) = (walkTail P n i v, k) at he
    obtain ⟨ht,hk⟩ := Prod.mk.inj he
    subst k
    rw [walkConditional_succ P n hi, walkConditional_succ P n hi]
    exact ih _ _ _ ht

def walkTest (n : ℕ) (Y A : WalkPath P n → ℂ) : ℂ :=
  ∑ w, (walkWeight P n w : ℂ) * Y w * A w

omit [Group G] in
private theorem walkTest_succ (n : ℕ) (Y A : WalkPath P (n+1) → ℂ) :
    walkTest P (n+1) Y A = ∑ h : ↥(P n).support, ((P n).mass h.val : ℂ) *
      walkTest P n (fun w => Y (w,h)) (fun w => A (w,h)) := by
  unfold walkTest
  rw [walkPath_sum]
  simp only [walkWeight, Complex.ofReal_mul, mul_sum, mul_assoc]

private theorem walkTest_conditional (n : ℕ) {i : ℕ} (hi : i ≤ n) (f : G → ℂ) (z : G)
    (A : WalkPath P n → ℂ) (hA : ∀ w v, walkTail P n i w = walkTail P n i v → A w = A v) :
    walkTest P n (walkConditional P n f z i) A = walkTest P n (walkConditional P n f z 0) A := by
  induction n, hi using Nat.le_induction generalizing z with
  | base =>
    obtain ⟨w,_⟩ : (univ : Finset (WalkPath P i)).Nonempty := by
      by_contra! h
      have h₁ := walkWeight_total P i
      rw [h, sum_empty] at h₁
      exact zero_ne_one h₁
    have hconst (v : WalkPath P i) : A v = A w := hA v w (walkTail_all P i le_rfl v w)
    unfold walkTest
    simp only [walkConditional_end, walkConditional_zero, hconst]
    rw [← sum_mul, ← sum_mul, ← Complex.ofReal_sum, walkWeight_total, Complex.ofReal_one, one_mul,
      ← sum_mul]
    rfl
  | succ n hi ih =>
    rw [walkTest_succ, walkTest_succ]
    apply sum_congr rfl
    intro h _
    simp only [walkConditional_succ P n hi, walkConditional_succ P n (Nat.zero_le _)]
    congr 1
    apply ih
    intro w v he
    apply hA
    simp only [walkTail, ite_eq_right (not_lt.mpr hi), he]
    rfl

/-- The inverse image of a given tail is a union of full earlier step spaces.
Testing with its indicator gives the conditional mean formula on that atom. -/
theorem walkConditional_mean (n : ℕ) {i : ℕ} (hi : i ≤ n) (f : G → ℂ) (z : G)
    (a : WalkPath P n) :
    (∑ w ∈ univ.filter (fun w => walkTail P n i w = a),
       (walkWeight P n w : ℂ) * walkConditional P n f z i w) =
    ∑ w ∈ univ.filter (fun w => walkTail P n i w = a),
       (walkWeight P n w : ℂ) * walkConditional P n f z 0 w := by
  let A (w : WalkPath P n) : ℂ := if walkTail P n i w = a then 1 else 0
  have hA (w v) (h : walkTail P n i w = walkTail P n i v) : A w = A v := by
    unfold A
    rw [h]
  simpa only [walkTest, A, mul_ite, mul_one, mul_zero, sum_filter] using
    walkTest_conditional P n hi f z A hA

variable {r : ℝ}

/-- Reverse the path filtration for every fixed endpoint z. -/
theorem walkConditional_variation (hr : 2 < r) (n : ℕ) (f : G → ℂ) (z : G) :
    (∑ w, walkWeight P n w * finiteVariation r (range (n+1))
      (fun i => walkConditional P n f z i w) ^ 2) ≤
      martingaleVariationConstant r * ∑ w, walkWeight P n w * ‖f ((walkProduct P n w)⁻¹*z)‖^2 := by
  let q (j : ℕ) := walkTail P n (n-j)
  let Y (j : ℕ) := walkConditional P n f z (n-j)
  have hNest (j : ℕ) (a b : WalkPath P n) (h : q j a = q j b) (i : ℕ) (hi : i ≤ j) :
      q i a = q i b := walkTail_nested P n (Nat.sub_le_sub_left hi n) h
  have hAdapt (j : ℕ) (a b : WalkPath P n) (h : q j a = q j b) : Y j a = Y j b :=
    walkConditional_adapted P n (Nat.sub_le n j) f z a b h
  have hMean (j : ℕ) (_ : j ≤ n) (a : WalkPath P n) :
      (∑ w ∈ univ.filter (fun w => q j w = a), (walkWeight P n w : ℂ) * Y j w) =
      ∑ w ∈ univ.filter (fun w => q j w = a), (walkWeight P n w : ℂ) * Y n w := by
    unfold Y q
    rw [Nat.sub_self]
    exact walkConditional_mean P n (Nat.sub_le n j) f z a
  have hV := finiteMartingaleVariation Y hr (walkWeight P n) (walkWeight_nonneg P n)
    q n hNest hAdapt hMean
  have hrange : (range (n+1)).image (fun j => n-j) = range (n+1) := by
    ext i
    simp only [mem_image,mem_range]
    constructor
    · rintro ⟨j,hj,rfl⟩
      omega
    · intro hi
      exact ⟨n-i,by omega,by omega⟩
  have hRev (w : WalkPath P n) : finiteVariation r (range (n+1)) (fun j => Y j w) =
      finiteVariation r (range (n+1)) (fun i => walkConditional P n f z i w) := by
    have hanti : StrictAntiOn (fun j => n-j) (range (n+1) : Set ℕ) := by
      intro i hi j hj hij
      have := mem_range.mp hj
      change n-j < n-i
      omega
    exact (finiteVariation_reverse hanti r (fun i => walkConditional P n f z i w)).trans
      (by rw [hrange])
  have hTerm (w : WalkPath P n) : Y n w = f ((walkProduct P n w)⁻¹*z) := by
    simp only [Y, Nat.sub_self, walkConditional_zero]
  simpa only [hRev, hTerm] using hV

omit [Group G] in
theorem finiteVariation_congr {ι E : Type*} [LinearOrder ι] [NormedAddCommGroup E]
    {T : Finset ι} {a b : ι → E} (h : ∀ i ∈ T, a i = b i) :
    finiteVariation r T a = finiteVariation r T b := by
  have hPeak : variationPeak T a = variationPeak T b := by
    apply le_antisymm
    · exact variationPeak_le (variationPeak_nonneg _ _) fun i hi =>
        (congrArg norm (h i hi)).trans_le (norm_le_variationPeak hi _)
    · exact variationPeak_le (variationPeak_nonneg _ _) fun i hi =>
        (congrArg norm (h i hi).symm).trans_le (norm_le_variationPeak hi _)
  have hInc (U : Finset ι) (hU : U ⊆ T) :
      variationIncrements r U a = variationIncrements r U b := by
    unfold variationIncrements
    congr 1
    refine sum_congr rfl fun e he => ?_
    obtain ⟨h₁,h₂,_⟩ := mem_variationEdges.mp he
    rw [h _ (hU h₁),h _ (hU h₂)]
  unfold finiteVariation
  rw [hPeak]
  congr 1
  exact le_antisymm
    (variationOsc_le fun U hU => (hInc U hU).trans_le (variationIncrements_le_osc hU r b))
    (variationOsc_le fun U hU => (hInc U hU).symm.trans_le (variationIncrements_le_osc hU r a))

omit [Group G] in
private theorem walkJensen_square (n : ℕ) (b : WalkPath P n → ℝ) :
    (∑ w, walkWeight P n w * b w)^2 ≤ ∑ w, walkWeight P n w * b w ^ 2 := by
  let A := ∑ w, walkWeight P n w * b w
  have h : 0 ≤ ∑ w, walkWeight P n w * (b w - A)^2 :=
    sum_nonneg fun w _ => mul_nonneg (walkWeight_nonneg P n w) (sq_nonneg _)
  have he (w : WalkPath P n) : walkWeight P n w * (b w - A)^2 =
      walkWeight P n w * b w^2 - 2 * A * (walkWeight P n w * b w) + walkWeight P n w * A^2 := by
    ring
  simp only [he, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, walkWeight_total] at h
  unfold A at h
  linarith

/-- Conditioning the tail means on the initial point is R R* at every prefix. -/
theorem walkConditional_average (n : ℕ) {i : ℕ} (hi : i ≤ n) (f : G → ℂ) (g : G) :
    (∑ w, walkWeight P n w • walkConditional P n f (walkProduct P n w * g) i w) =
      walkComparison P i f g := by
  simp only [walkConditional, inv_mul_cancel_left, Complex.real_smul]
  exact walkPrefix_average P n hi (walkAdjoint P i f) g

theorem walkComparison_jensen (hr : 2 < r) (n : ℕ) (f : G → ℂ) (g : G) :
    finiteVariation r (range (n+1)) (fun i => walkComparison P i f g) ^ 2 ≤
      ∑ w, walkWeight P n w * finiteVariation r (range (n+1))
        (fun i => walkConditional P n f (walkProduct P n w * g) i w) ^ 2 := by
  let a (w : WalkPath P n) (i : ℕ) := walkConditional P n f (walkProduct P n w * g) i w
  have hEq : finiteVariation r (range (n+1)) (∑ w, walkWeight P n w • a w) =
      finiteVariation r (range (n+1)) (fun i => walkComparison P i f g) := by
    refine finiteVariation_congr fun i hi => ?_
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply]
    exact walkConditional_average P n (Nat.le_of_lt_succ (mem_range.mp hi)) f g
  rw [← hEq]
  exact (pow_le_pow_left₀ (finiteVariation_nonneg _ _ _)
    (finiteVariation_jensen (by linarith : 1 ≤ r) _ univ (walkWeight P n) a
      (fun w _ => walkWeight_nonneg P n w)) 2).trans
    (walkJensen_square P n fun w => finiteVariation r (range (n+1)) (a w))

/-- A finite family of starting points maps into a finite family of endpoints.
For every fixed path this change of variables is injective. -/
theorem walkComparison_window (hr : 2 < r) (n : ℕ) (f : G → ℂ)
    (hf : Summable fun g => ‖f g‖^2) (A : Finset G) :
    (∑ g ∈ A, finiteVariation r (range (n+1)) (fun i => walkComparison P i f g) ^ 2) ≤
      martingaleVariationConstant r * ∑' g, ‖f g‖^2 := by
  let L (w : WalkPath P n) (g : G) := walkProduct P n w * g
  let B := univ.biUnion fun w => A.image (L w)
  let V (w : WalkPath P n) (z : G) :=
    finiteVariation r (range (n+1)) (fun i => walkConditional P n f z i w) ^ 2
  let F (w : WalkPath P n) (z : G) := ‖f ((walkProduct P n w)⁻¹*z)‖^2
  have hV (w : WalkPath P n) : (∑ g ∈ A, V w (L w g)) ≤ ∑ z ∈ B, V w z := by
    have hInj : Set.InjOn (L w) (A : Set G) := fun _ _ _ _ h => mul_left_cancel h
    have hSub : A.image (L w) ⊆ B := fun _ hz => mem_biUnion.mpr ⟨w,mem_univ w,hz⟩
    rw [← sum_image (f := V w) hInj]
    exact sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => sq_nonneg _
  have hF (w : WalkPath P n) : (∑ z ∈ B, F w z) ≤ ∑' g, ‖f g‖^2 := by
    have hInj : Set.InjOn (fun z => (walkProduct P n w)⁻¹*z) (B : Set G) :=
      fun _ _ _ _ h => mul_left_cancel h
    unfold F
    rw [← sum_image (f := fun g => ‖f g‖^2) hInj]
    exact hf.sum_le_tsum _ (fun _ _ => sq_nonneg _)
  have hSum : (∑ z ∈ B, ∑ w, walkWeight P n w * F w z) ≤ ∑' g, ‖f g‖^2 := by
    rw [sum_comm]
    simp only [← mul_sum]
    refine (sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hF w)
      (walkWeight_nonneg P n w)).trans_eq ?_
    rw [← sum_mul, walkWeight_total, one_mul]
  calc
    _ ≤ ∑ g ∈ A, ∑ w, walkWeight P n w * V w (L w g) :=
      sum_le_sum fun g _ => walkComparison_jensen P hr n f g
    _ ≤ ∑ z ∈ B, ∑ w, walkWeight P n w * V w z := by
      rw [sum_comm, sum_comm (s := B)]
      simp only [← mul_sum]
      exact sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hV w) (walkWeight_nonneg P n w)
    _ ≤ ∑ z ∈ B, martingaleVariationConstant r * ∑ w, walkWeight P n w * F w z :=
      sum_le_sum fun z _ => walkConditional_variation P hr n f z
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hSum (martingaleVariationConstant_pos hr).le

/-- The walk comparison path J at every finite set of dyadic exponents.
The counting L² estimate holds on arbitrary groups, uniformly in the laws P. -/
theorem walkVariation (hr : 2 < r) (T : Finset ℕ) (f : G → ℂ)
    (hf : Summable fun g => ‖f g‖^2) :
    Summable (fun g => finiteVariation r T (fun j => walkComparison P (j+1) f g) ^ 2) ∧
    (∑' g, finiteVariation r T (fun j => walkComparison P (j+1) f g) ^ 2) ≤
      martingaleVariationConstant r * ∑' g, ‖f g‖^2 := by
  let n := T.sup (fun j => j+1)
  have hSub : T.image (fun j => j+1) ⊆ range (n+1) := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := fun j => j+1) hj))
  have hmono : StrictMonoOn (fun j : ℕ => j+1) (T : Set ℕ) :=
    fun _ _ _ _ h => Nat.succ_lt_succ h
  have hBound (A : Finset G) :
      (∑ g ∈ A, finiteVariation r T (fun j => walkComparison P (j+1) f g) ^ 2) ≤
        martingaleVariationConstant r * ∑' g, ‖f g‖^2 := by
    refine le_trans ?_ (walkComparison_window P hr n f hf A)
    refine sum_le_sum fun g _ => pow_le_pow_left₀ (finiteVariation_nonneg _ _ _) ?_ 2
    exact (finiteVariation_reindex hmono r (fun i => walkComparison P i f g)).trans_le
      (finiteVariation_mono hSub _ _)
  exact ⟨summable_of_sum_le (fun _ => sq_nonneg _) hBound,
    Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) hBound⟩

/-- Adjoint identity on finitely supported functions. The two windows need not agree. -/
theorem walkAverage_adjoint_pair (n : ℕ) (A B : Finset G) (f g : G → ℂ)
    (hf : ∀ x ∉ A, f x = 0) (hg : ∀ y ∉ B, g y = 0) :
    (∑ x ∈ A, star (f x) * walkAverage P n g x) =
      ∑ y ∈ B, star (walkAdjoint P n f y) * g y := by
  unfold walkAverage walkAdjoint
  simp only [Complex.star_def, map_sum, map_mul, Complex.conj_ofReal, mul_sum, sum_mul]
  rw [sum_comm, sum_comm (s := B)]
  refine sum_congr rfl fun w _ => ?_
  let h := walkProduct P n w
  let D := A.image (fun x => h*x)
  let F (y : G) := (walkWeight P n w : ℂ) * star (f (h⁻¹*y)) * g y
  have hInj : Set.InjOn (fun x => h*x) (A : Set G) := fun _ _ _ _ he => mul_left_cancel he
  calc
    _ = ∑ y ∈ D, F y := by
      rw [sum_image hInj]
      refine sum_congr rfl fun x _ => ?_
      simp only [F, inv_mul_cancel_left, Complex.star_def, h]
      ring
    _ = ∑ y ∈ D ∪ B, F y := by
      apply sum_subset subset_union_left
      intro y _ hy
      have hA : h⁻¹ * y ∉ A := fun hm =>
        hy (mem_image.mpr ⟨h⁻¹*y,hm,mul_inv_cancel_left _ _⟩)
      simp [F,hf _ hA]
    _ = ∑ y ∈ B, F y := by
      symm
      apply sum_subset subset_union_right
      intro y _ hy
      simp [F,hg _ hy]
    _ = _ := rfl

/-- The comparison kernel is the law of v₁⁻¹ v₂ for independent path products. -/
theorem walkComparison_pairLaw (n : ℕ) (f : G → ℂ) (g : G) :
    walkComparison P n f g =
      ∑ w₂ : WalkPath P n, ∑ w₁ : WalkPath P n,
        ((walkWeight P n w₂ * walkWeight P n w₁ : ℝ) : ℂ) *
          f (((walkProduct P n w₁)⁻¹ * walkProduct P n w₂) * g) := by
  simp only [walkComparison, walkAverage, walkAdjoint, mul_sum, Complex.ofReal_mul, mul_assoc]

namespace GradedModel

open MeasureTheory
open scoped ContDiff

variable {d : ℕ} (M : GradedModel d)

def walkBump :
    letI := M.finiteIndex
    ContDiffBump (0 : M.Index → ℝ) := by
  letI := M.finiteIndex
  exact ⟨1,2,by norm_num,by norm_num⟩

def walkDensity : (M.Index → ℝ) → ℝ :=
  letI := M.finiteIndex
  M.walkBump.normed volume

/-- A fixed smooth density, positive on the open ball of radius two. -/
theorem walkDensity_properties :
    letI := M.finiteIndex
    ContDiff ℝ ∞ M.walkDensity ∧ HasCompactSupport M.walkDensity ∧
      (∫ x, M.walkDensity x) = 1 ∧
      (∀ x, 0 ≤ M.walkDensity x) ∧ Function.support M.walkDensity = Metric.ball 0 2 := by
  let _ := M.finiteIndex
  exact ⟨M.walkBump.contDiff_normed, M.walkBump.hasCompactSupport_normed,
    M.walkBump.integral_normed, M.walkBump.nonneg_normed, M.walkBump.support_normed_eq⟩

def walkGrid (j : ℕ) : Finset (M.Point ℤ) :=
  (M.profileGrid 2 ((2 : ℝ)^j)).image fun z => (⟨z⟩ : M.Point ℤ)

variable [M.ProductLaws]

theorem mem_walkGrid (j : ℕ) (g : M.Point ℤ) :
    letI := M.finiteIndex
    g ∈ M.walkGrid j ↔ ‖(M.scaledRealPoint ((2 : ℝ)^j) g).coord‖ ≤ 2 := by
  let _ := M.finiteIndex
  rw [M.scaledRealPoint_coord, ← M.mem_profileGrid (by norm_num) (by positivity), walkGrid]
  constructor
  · intro h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    exact hz
  · exact fun h => mem_image.mpr ⟨g.coord,h,rfl⟩

/-- The unnormalized mass includes the volume of a mesh box. -/
def walkSample (j : ℕ) (g : M.Point ℤ) : ℝ :=
  (((2:ℝ)^j)^M.homogeneousDimension)⁻¹ *
    M.walkDensity (M.scaledRealPoint ((2:ℝ)^j) g).coord

theorem walkSample_nonneg (j : ℕ) (g : M.Point ℤ) : 0 ≤ M.walkSample j g :=
  mul_nonneg (by positivity) (M.walkDensity_properties.2.2.2.1 _)

theorem walkSample_zero_outside (j : ℕ) (g : M.Point ℤ) (hg : g ∉ M.walkGrid j) :
    M.walkSample j g = 0 := by
  let _ := M.finiteIndex
  have hz : (M.scaledRealPoint ((2:ℝ)^j) g).coord ∉ Function.support M.walkDensity := by
    rw [M.walkDensity_properties.2.2.2.2, Metric.mem_ball, dist_zero_right]
    exact fun h => hg ((M.mem_walkGrid j g).mpr h.le)
  unfold walkSample
  rw [not_not.mp hz, mul_zero]

theorem walkSample_mass_pos (j : ℕ) : 0 < ∑ g ∈ M.walkGrid j, M.walkSample j g := by
  let _ := M.finiteIndex
  have h0 : 0 < M.walkDensity 0 := by
    refine lt_of_le_of_ne (M.walkDensity_properties.2.2.2.1 _) (Ne.symm ?_)
    change (0 : M.Index → ℝ) ∈ Function.support M.walkDensity
    rw [M.walkDensity_properties.2.2.2.2]
    exact Metric.mem_ball_self (by norm_num)
  have h1 : (M.scaledRealPoint ((2:ℝ)^j) 1).coord = 0 := by rw [map_one]; rfl
  have h1' : 1 ∈ M.walkGrid j := by rw [M.mem_walkGrid, h1, norm_zero]; norm_num
  refine sum_pos' (fun g _ => M.walkSample_nonneg j g) ⟨1,h1',?_⟩
  rw [walkSample, h1]
  exact mul_pos (by positivity) h0

/-- Normalize separately at each dyadic scale, including the smallest scales. -/
def dyadicWalkStep (j : ℕ) : WalkStep (M.Point ℤ) where
  support := M.walkGrid j
  mass g := M.walkSample j g / ∑ h ∈ M.walkGrid j, M.walkSample j h
  nonneg g _ := div_nonneg (M.walkSample_nonneg j g) (M.walkSample_mass_pos j).le
  total := by rw [← sum_div, div_self (M.walkSample_mass_pos j).ne']

theorem dyadicWalkVariation (hr : 2 < r) (T : Finset ℕ) (f : M.Point ℤ → ℂ)
    (hf : Summable fun g => ‖f g‖^2) :
    Summable (fun g => finiteVariation r T (fun j => walkComparison M.dyadicWalkStep (j+1) f g) ^ 2) ∧
    (∑' g, finiteVariation r T (fun j => walkComparison M.dyadicWalkStep (j+1) f g) ^ 2) ≤
      martingaleVariationConstant r * ∑' g, ‖f g‖^2 :=
  walkVariation M.dyadicWalkStep hr T f hf

end GradedModel

end NilpotentActions
end
