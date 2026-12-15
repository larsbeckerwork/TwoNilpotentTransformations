module

public import Nilpotent.Groups.Coordinates

/-!
# Lyndon brackets
-/

@[expose] public section

noncomputable section
open Finset
namespace NilpotentActions.WordAlgebra

abbrev Word := FreeMonoid Bool
abbrev Algebra := MonoidAlgebra ℚ Word

/-- Elements whose coefficients vanish on all words of degree below k. -/
def StartsAt (k : ℕ) (x : Algebra) : Prop :=
  ∀ w : Word, w.length < k → x.coeff w = 0

theorem startsAt_zero (x : Algebra) : StartsAt 0 x :=
  fun _ hw => (Nat.not_lt_zero _ hw).elim

theorem StartsAt.mono {k l : ℕ} {x : Algebra} (hx : StartsAt l x) (h : k ≤ l) :
    StartsAt k x := fun w hw => hx w (hw.trans_le h)

theorem StartsAt.mul {a b : ℕ} {x y : Algebra} (hx : StartsAt a x) (hy : StartsAt b y) :
    StartsAt (a+b) (x*y) := by
  classical
  intro w hw
  rw [MonoidAlgebra.coeff_mul]
  unfold Finsupp.sum
  apply Finset.sum_eq_zero
  intro u _
  apply Finset.sum_eq_zero
  intro v _
  change (if u * v = w then x.coeff u * y.coeff v else 0) = 0
  split_ifs with h
  · have hlen : u.length + v.length < a+b := by
      rw [← FreeMonoid.length_mul, h]
      exact hw
    by_cases hu : u.length < a
    · rw [hx u hu, zero_mul]
    · have hv : v.length < b := by omega
      rw [hy v hv, mul_zero]
  · rfl

theorem StartsAt.pow {x : Algebra} {k : ℕ} (hx : StartsAt k x) (n : ℕ) :
    StartsAt (n*k) (x^n) := by
  induction n with
  | zero => simpa using startsAt_zero (1 : Algebra)
  | succ n ih =>
    rw [Nat.succ_mul, pow_succ]
    exact ih.mul hx

/-- Quotient by the terms of degree greater than the chosen class. -/
def truncation (d : ℕ) : RingCon Algebra where
  r x y := ∀ w : Word, w.length ≤ d → x.coeff w = y.coeff w
  iseqv := ⟨fun _ _ _ => rfl, fun h w hw => (h w hw).symm,
    fun h h' w hw => (h w hw).trans (h' w hw)⟩
  add' := by
    intro x y u v hxy huv w hw
    simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, hxy w hw, huv w hw]
  mul' := by
    intro x y u v hxy huv w hw
    have h₁ : StartsAt (d+1) (x-y) := by
      intro v hv
      simp [MonoidAlgebra.coeff_sub, hxy v (Nat.le_of_lt_succ hv)]
    have h₂ : StartsAt (d+1) (u-v) := by
      intro w hw
      simp [MonoidAlgebra.coeff_sub, huv w (Nat.le_of_lt_succ hw)]
    have h₃ := h₁.mul (startsAt_zero u)
    have h₄ := (startsAt_zero y).mul h₂
    have hw' : w.length < d+1 := Nat.lt_succ_of_le hw
    have ha₃ := h₃ w (by simpa using hw')
    have ha₄ := h₄ w (by simpa using hw')
    have hdiff : x*u-y*v = (x-y)*u+y*(u-v) := by noncomm_ring
    have heq := congrArg (fun z : Algebra => z.coeff w) hdiff
    simp only [MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_add,
      Finsupp.sub_apply, Finsupp.add_apply, ha₃, ha₄, add_zero] at heq
    exact sub_eq_zero.mp heq

abbrev Truncated (d : ℕ) := (truncation d).Quotient

def truncate (d : ℕ) : Algebra →+* Truncated d := (truncation d).mk'

theorem truncate_zero_of_startsAt {d : ℕ} {x : Algebra} (hx : StartsAt (d+1) x) :
    truncate d x = 0 := by
  change (truncation d).mk' x = (truncation d).mk' 0
  apply Quotient.sound
  intro w hw
  simpa using hx w (Nat.lt_succ_of_le hw)

theorem truncate_augmentation_pow_eq_zero (d : ℕ) {x : Algebra} (hx : StartsAt 1 x) :
    truncate d x ^ (d+1) = 0 := by
  rw [← map_pow]
  exact truncate_zero_of_startsAt (by simpa using hx.pow (d+1))

theorem truncate_augmentation_prod_eq_zero {d : ℕ} (xs : List Algebra)
    (hl : d+1 ≤ xs.length) (hx : ∀ x ∈ xs, StartsAt 1 x) :
    truncate d xs.prod = 0 := by
  have hfull : StartsAt xs.length xs.prod := by
    clear hl
    induction xs with
    | nil => exact startsAt_zero 1
    | cons x ys ih =>
      have h₁ : StartsAt 1 x := hx x (List.mem_cons_self ..)
      have h₂ : StartsAt ys.length ys.prod := ih (fun x hx' => hx x (List.mem_cons_of_mem _ hx'))
      simpa only [Nat.add_comm 1, List.length_cons, List.prod_cons] using h₁.mul h₂
  exact truncate_zero_of_startsAt (hfull.mono hl)

abbrev ShortWord (d : ℕ) := {w : Word // w.length ≤ d}

instance (d : ℕ) : Finite (ShortWord d) := by
  let f (p : Σ n : Fin (d+1), Fin n.val → Bool) : ShortWord d :=
    ⟨FreeMonoid.ofList (List.ofFn p.2), by
      change (List.ofFn p.2).length ≤ d
      simpa using Nat.le_of_lt_succ p.1.isLt⟩
  apply Finite.of_surjective f
  rintro ⟨w, hw⟩
  let l := FreeMonoid.toList w
  have hl : l.length ≤ d := hw
  refine ⟨⟨⟨l.length, Nat.lt_succ_of_le hl⟩, l.get⟩, Subtype.ext ?_⟩
  change FreeMonoid.ofList (List.ofFn l.get) = w
  rw [List.ofFn_get, FreeMonoid.ofList_toList]

def shortCoeff {d : ℕ} (x : Truncated d) (w : ShortWord d) : ℚ :=
  Quotient.liftOn x (fun a : Algebra => a.coeff w.val) (fun _ _ h => h w.val w.property)

@[simp] theorem shortCoeff_truncate {d : ℕ} (x : Algebra) (w : ShortWord d) :
    shortCoeff (truncate d x) w = x.coeff w.val := rfl

theorem shortCoeff_ext {d : ℕ} {x y : Truncated d} (h : ∀ w, shortCoeff x w = shortCoeff y w) : x = y := by
  induction x using Quotient.inductionOn with
  | _ a =>
    induction y using Quotient.inductionOn with
    | _ b =>
      apply Quotient.sound
      intro w hw
      exact h ⟨w, hw⟩

def wordVector (d : ℕ) (w : Word) : Truncated d := truncate d (MonoidAlgebra.single w 1)

theorem wordVector_one (d : ℕ) : wordVector d 1 = 1 := by
  change truncate d (1 : Algebra) = 1
  exact map_one _

theorem wordVector_mul (d : ℕ) (u v : Word) : wordVector d u * wordVector d v = wordVector d (u*v) := by
  rw [wordVector, wordVector, ← map_mul, MonoidAlgebra.single_mul_single, one_mul]
  rfl

theorem wordVector_large {d : ℕ} {w : Word} (hw : d < w.length) : wordVector d w = 0 := by
  classical
  apply truncate_zero_of_startsAt
  intro v hv
  change (Finsupp.single w (1 : ℚ)) v = 0
  rw [Finsupp.single_apply]
  apply ite_eq_right
  intro h
  subst v
  omega

/-- Coordinates in the words of degree at most the truncation level. -/
def fromShortCoeffs (d : ℕ) (f : ShortWord d → ℚ) : Truncated d := by
  classical
  let := Fintype.ofFinite (ShortWord d)
  exact truncate d (∑ w : ShortWord d, MonoidAlgebra.single w.val (f w))

theorem shortCoeff_fromShortCoeffs (d : ℕ) (f : ShortWord d → ℚ) (w : ShortWord d) :
    shortCoeff (fromShortCoeffs d f) w = f w := by
  classical
  let := Fintype.ofFinite (ShortWord d)
  rw [fromShortCoeffs, shortCoeff_truncate]
  simp only [MonoidAlgebra.coeff_sum, Finset.sum_apply']
  change (∑ c : ShortWord d, (Finsupp.single c.val (f c)) w.val) = f w
  simp only [Finsupp.single_apply, Subtype.val_inj, sum_ite_eq', mem_univ, ite_true]

theorem fromShortCoeffs_shortCoeff {d : ℕ} (a : Truncated d) :
    fromShortCoeffs d (shortCoeff a) = a := by
  apply shortCoeff_ext
  intro w
  exact shortCoeff_fromShortCoeffs _ _ _

def shortWordCoordinates (d : ℕ) : Truncated d ≃ (ShortWord d → ℚ) where
  toFun := shortCoeff
  invFun := fromShortCoeffs d
  left_inv := fromShortCoeffs_shortCoeff
  right_inv f := funext (shortCoeff_fromShortCoeffs d f)

end NilpotentActions.WordAlgebra
end

section
namespace NilpotentActions

open List
variable {α : Type*} [LinearOrder α]

/-- Lyndon words are nonempty and precede each proper nonempty suffix in lexicographic order. -/
def IsLyndon (w : List α) : Prop := w ≠ [] ∧ ∀ s : List α, s <:+ w → s ≠ [] → s ≠ w → w < s

theorem isLyndon_singleton (a : α) : IsLyndon [a] := by
  refine ⟨by simp, ?_⟩
  intro s hs hne hproper
  have hl : s.length ≤ 1 := by simpa using hs.length_le
  have hpos : 0 < s.length := List.length_pos_iff.mpr hne
  exact (hproper (hs.sublist.eq_of_length_le (by simpa using (show 1 ≤ s.length by omega)))).elim

private theorem lex_append_prefix (p : List α) {u v : List α} (h : u < v) : p++u < p++v := by
  change List.Lex (· < ·) u v at h
  induction p with
  | nil => exact h
  | cons x p ih => exact List.Lex.cons ih

private theorem lex_lt_of_proper_prefix {u v : List α} (h : u <+: v) (hne : u ≠ v) : u < v := by
  obtain ⟨p, rfl⟩ := h
  cases p with
  | nil => exact (hne (List.append_nil u).symm).elim
  | cons x p =>
    simpa only [List.append_nil] using lex_append_prefix u (show ([] : List α) < x::p from List.Lex.nil)

private theorem lex_append_source_of_not_prefix {u v : List α} (h : u < v) (hp : ¬ u <+: v)
    (w : List α) : u++w < v := by
  change List.Lex (· < ·) u v at h
  induction h with
  | nil => exact (hp List.nil_prefix).elim
  | rel ht => exact List.Lex.rel ht
  | @cons a u v h ih =>
    exact List.Lex.cons (ih (fun h => hp (List.cons_prefix_cons.mpr ⟨rfl,h⟩)))

private theorem lex_append_both_of_not_prefix {u v : List α} (h : u < v) (hp : ¬ u <+: v)
    (w : List α) : u++w < v++w := by
  change List.Lex (· < ·) u v at h
  induction h with
  | nil => exact (hp List.nil_prefix).elim
  | rel ht => exact List.Lex.rel ht
  | @cons a u v h ih =>
    exact List.Lex.cons (ih (fun h => hp (List.cons_prefix_cons.mpr ⟨rfl,h⟩)))

theorem IsLyndon.append_lt_right {u v : List α} (hv : IsLyndon v) (hu : u ≠ []) (h : u < v) :
    u++v < v := by
  by_cases hp : u <+: v
  · obtain ⟨p, rfl⟩ := hp
    have hp₀ : p ≠ [] := by
      intro he
      subst p
      simp at h
    have hp₁ : p ≠ u++p := by
      intro he
      have hl := congrArg List.length he
      have hu' := List.length_pos_iff.mpr hu
      simp only [List.length_append] at hl
      omega
    exact lex_append_prefix u (hv.2 p (List.suffix_append _ _) hp₀ hp₁)
  · exact lex_append_source_of_not_prefix h hp v

theorem IsLyndon.append {u v : List α} (hu : IsLyndon u) (hv : IsLyndon v) (h : u < v) :
    IsLyndon (u++v) := by
  refine ⟨by simp [hu.1], ?_⟩
  intro s hs hs₀ hs₁
  obtain ⟨p, hp⟩ := hs
  have hpre : p <+: u++v := ⟨s,hp⟩
  rcases List.prefix_or_prefix_of_prefix hpre (List.prefix_append u v) with ⟨t, ht⟩ | ⟨t, ht⟩
  · have heq : s = t++v := by
      apply List.append_cancel_left (as := p)
      rw [← List.append_assoc, ht, hp]
    by_cases ht₀ : t = []
    · simpa [heq, ht₀] using hv.append_lt_right hu.1 h
    have ht₁ : t ≠ u := by
      intro he
      exact hs₁ (heq.trans (congrArg (· ++ v) he))
    have hut := hu.2 t ⟨p,ht⟩ ht₀ ht₁
    have hnp : ¬ u <+: t := fun hh => ht₁ (List.IsSuffix.eq_of_length_le ⟨p,ht⟩ hh.length_le)
    rw [heq]
    exact lex_append_both_of_not_prefix hut hnp v
  · have heq : t++s = v := by
      apply List.append_cancel_left (as := u)
      rw [← List.append_assoc, ht, hp]
    have hbase := hv.append_lt_right hu.1 h
    by_cases he : s = v
    · simpa [he] using hbase
    · exact hbase.trans (hv.2 s ⟨t,heq⟩ hs₀ he)

theorem IsLyndon.append_lt_comm {u v : List α} (hu : IsLyndon u) (hv : IsLyndon v) (h : u < v) :
    u++v < v++u := by
  have hne : v ≠ v++u := by
    intro hh
    have hlen := congrArg List.length hh
    have hp := List.length_pos_iff.mpr hu.1
    simp only [List.length_append] at hlen
    omega
  exact (hv.append_lt_right hu.1 h).trans (lex_lt_of_proper_prefix (List.prefix_append v u) hne)

omit [LinearOrder α] in
private theorem suffix_ne_of_proper_chain {s v w : List α} (hsv : s <:+ v) (hvw : v <:+ w)
    (h : v ≠ w) : s ≠ w := by
  intro hs
  subst s
  exact h ((hvw.eq_of_length_le hsv.length_le))

/-- The least proper nonempty suffix is Lyndon and is the longest proper Lyndon suffix. -/
theorem exists_standard_suffix (w : List α) (hw : 1 < w.length) :
    ∃ v : List α, v <:+ w ∧ v ≠ w ∧ IsLyndon v ∧
      (∀ s : List α, s <:+ w → s ≠ [] → s ≠ w → v ≤ s) ∧
      ∀ s : List α, s <:+ w → s ≠ w → IsLyndon s → s.length ≤ v.length := by
  classical
  let suffixes := (tails w).toFinset.filter fun s => s ≠ [] ∧ s ≠ w
  have hspec (s : List α) : s ∈ suffixes ↔ s <:+ w ∧ s ≠ [] ∧ s ≠ w := by
    simp only [suffixes, Finset.mem_filter, List.mem_toFinset, List.mem_tails]
  have hne : suffixes.Nonempty := by
    cases w with
    | nil => simp at hw
    | cons a s =>
      refine ⟨s, (hspec s).mpr ⟨List.suffix_cons a s, ?_, ?_⟩⟩
      · intro h
        simp [h] at hw
      · intro h
        have hl := congrArg List.length h
        simp at hl
  let v := suffixes.min' hne
  obtain ⟨hvw, hv₀, hvw'⟩ := (hspec v).mp (suffixes.min'_mem hne)
  have hmin (s : List α) (hs : s <:+ w) (hs₀ : s ≠ []) (hs' : s ≠ w) : v ≤ s :=
    suffixes.min'_le _ ((hspec s).mpr ⟨hs,hs₀,hs'⟩)
  have hvL : IsLyndon v := ⟨hv₀, fun s hs h₀ hne =>
    lt_of_le_of_ne (hmin s (hs.trans hvw) h₀ (suffix_ne_of_proper_chain hs hvw hvw')) hne.symm⟩
  refine ⟨v, hvw, hvw', hvL, hmin, fun s hsw hsw' hsL => ?_⟩
  by_contra! hlt
  have hvs : v <:+ s := List.suffix_of_suffix_length_le hvw hsw hlt.le
  have hne : v ≠ s := fun h => (ne_of_lt hlt) (congrArg List.length h)
  exact (not_lt_of_ge (hmin s hsw hsL.1 hsw')) (hsL.2 v hvs hv₀ hne)

/-- The least nonempty suffix, allowing the whole word, is Lyndon. -/
private theorem exists_least_nonempty_suffix (w : List α) (hw : w ≠ []) :
    ∃ s : List α, s <:+ w ∧ IsLyndon s ∧ ∀ t, t <:+ w → t ≠ [] → s ≤ t := by
  classical
  let suffixes := (tails w).toFinset.filter fun s => s ≠ []
  have hspec (s : List α) : s ∈ suffixes ↔ s <:+ w ∧ s ≠ [] := by
    simp only [suffixes, Finset.mem_filter, List.mem_toFinset, List.mem_tails]
  have hne : suffixes.Nonempty := ⟨w, (hspec w).mpr ⟨List.suffix_refl _, hw⟩⟩
  let s := suffixes.min' hne
  have hs := (hspec s).mp (suffixes.min'_mem hne)
  have hmin (t : List α) (ht : t <:+ w) (ht₀ : t ≠ []) : s ≤ t :=
    suffixes.min'_le _ ((hspec t).mpr ⟨ht, ht₀⟩)
  exact ⟨s, hs.1, ⟨hs.2, fun t ht ht₀ hts => lt_of_le_of_ne (hmin t (ht.trans hs.1) ht₀) hts.symm⟩, hmin⟩

/-- Splitting a Lyndon word at its longest proper Lyndon suffix produces two Lyndon factors. -/
theorem IsLyndon.exists_standard_split {w : List α} (h : IsLyndon w) (hw : 1 < w.length) :
    ∃ u v, w = u++v ∧ IsLyndon u ∧ IsLyndon v ∧ u < v ∧
      ∀ s, s <:+ w → s ≠ w → IsLyndon s → s.length ≤ v.length := by
  obtain ⟨v, hvw, hvw', hv, hvmin, hvlong⟩ := exists_standard_suffix w hw
  have hword := h.2 v hvw hv.1 hvw'
  obtain ⟨u, hu⟩ := hvw
  have hu₀ : u ≠ [] := by rintro rfl; exact hvw' (by simpa using hu)
  have huv : u < v := by
    have hne : u ≠ u++v := by
      intro he
      have h₁ := List.length_pos_iff.mpr hv.1
      have hl := congrArg List.length he
      simp only [List.length_append] at hl
      omega
    exact ((lex_lt_of_proper_prefix (List.prefix_append u v) hne).trans_eq hu).trans hword
  refine ⟨u,v,hu.symm,⟨hu₀,?_⟩,hv,huv,hvlong⟩
  intro t ht ht₀ htu
  by_contra! hle
  obtain ⟨s, hsu, hsL, hsmin⟩ := exists_least_nonempty_suffix u hu₀
  have hst := hsmin t ht ht₀
  have htu' : t < u := lt_of_le_of_ne hle htu
  have hsu' : s ≠ u := (hst.trans_lt htu').ne
  have hsv := (hst.trans hle).trans_lt huv
  have hsvL := hsL.append hv hsv
  have hsuf : s++v <:+ w := by
    obtain ⟨p,hp⟩ := hsu
    exact ⟨p, by rw [← List.append_assoc, hp, hu]⟩
  have hsuf' : s++v ≠ w := by
    intro he
    exact hsu' (List.append_cancel_right (he.trans hu.symm))
  have hlong := hvlong (s++v) hsuf hsuf' hsvL
  have hspos := List.length_pos_iff.mpr hsL.1
  simp only [List.length_append] at hlong
  omega

theorem standard_split_iff_suffix_ge {u v : List α} (hv : IsLyndon v) :
    (∀ s, s <:+ u++v → s ≠ u++v → IsLyndon s → s.length ≤ v.length) ↔
      ∀ t, t <:+ u → t ≠ [] → t ≠ u → v ≤ t := by
  constructor
  · intro h t htu ht₀ htu'
    by_contra! htt
    obtain ⟨s, hst, hs, hsmin⟩ := exists_least_nonempty_suffix t ht₀
    have hsv := (hsmin t (List.suffix_refl _) ht₀).trans_lt htt
    have hsu := hst.trans htu
    have hsu' : s ≠ u := suffix_ne_of_proper_chain hst htu htu'
    have hsw : s++v <:+ u++v := (List.suffix_append_self_iff).2 hsu
    have hsw' : s++v ≠ u++v := fun he => hsu' (List.append_cancel_right he)
    have hbound := h (s++v) hsw hsw' (hs.append hv hsv)
    have hpos := List.length_pos_iff.mpr hs.1
    simp only [List.length_append] at hbound
    omega
  · intro h s hs hs' hsL
    by_contra! hlong
    obtain ⟨p,hp⟩ := hs
    have hp₀ : p <+: u++v := ⟨s,hp⟩
    rcases List.prefix_or_prefix_of_prefix hp₀ (List.prefix_append u v) with ⟨t,ht⟩ | ⟨t,ht⟩
    · have heq : s = t++v := by
        apply List.append_cancel_left (as := p)
        rw [← List.append_assoc, ht, hp]
      have ht₀ : t ≠ [] := fun hh => by simp [heq, hh] at hlong
      have ht₁ : t ≠ u := fun hh => hs' (heq.trans (congrArg (· ++ v) hh))
      have hvs : v <:+ s := by rw [heq]; exact List.suffix_append _ _
      have hne : v ≠ s := fun he => (ne_of_lt hlong) (congrArg List.length he)
      have hlt := hsL.2 v hvs hv.1 hne
      rw [heq] at hlt
      have hne' : t ≠ t++v := by
        intro h'
        have hpos := List.length_pos_iff.mpr hv.1
        have hlen := congrArg List.length h'
        simp only [List.length_append] at hlen
        omega
      have htv := (lex_lt_of_proper_prefix (List.prefix_append t v) hne').trans hlt
      exact (not_lt_of_ge (h t ⟨p,ht⟩ ht₀ ht₁)) htv
    · have heq : t++s = v := by
        apply List.append_cancel_left (as := u)
        rw [← List.append_assoc, ht, hp]
      exact (not_lt_of_ge (show s.length ≤ v.length from (show s <:+ v from ⟨t,heq⟩).length_le)) hlong

end NilpotentActions
end

section
namespace NilpotentActions.WordAlgebra

open Finset

private theorem lex_append_of_not_prefix {α : Type*} [LinearOrder α] {a b : List α}
    (h : a < b) (hp : ¬ a <+: b) (c d : List α) : a++c < b++d := by
  change List.Lex (· < ·) a b at h
  induction h with
  | nil => exact (hp List.nil_prefix).elim
  | rel h => exact List.Lex.rel h
  | @cons x a b hab ih =>
    exact List.Lex.cons (ih (fun h => hp (List.cons_prefix_cons.mpr ⟨rfl,h⟩)))

private theorem lex_append_left_le {α : Type*} [LinearOrder α] (a : List α) {b c : List α}
    (h : b ≤ c) : a++b ≤ a++c := by
  rcases lt_or_eq_of_le h with hlt | rfl
  · apply le_of_lt
    change List.Lex (· < ·) b c at hlt
    induction a with
    | nil => exact hlt
    | cons x a ih => exact List.Lex.cons ih
  · exact le_rfl

theorem append_le_append_of_length_eq {α : Type*} [LinearOrder α] {a b c d : List α}
    (h₁ : a ≤ b) (h₂ : c ≤ d) (hl : a.length = b.length) : a++c ≤ b++d := by
  rcases lt_or_eq_of_le h₁ with ha | rfl
  · exact (lex_append_of_not_prefix ha (fun hp => ha.ne (hp.eq_of_length_le hl.ge)) c d).le
  · exact lex_append_left_le _ h₂

variable {R : Type*} [Ring R]

/-- A homogeneous element with coefficient one at its least word. -/
structure HasLeading (w : Word) (a : MonoidAlgebra R Word) : Prop where
  lead : a.coeff w = 1
  support (v : Word) : a.coeff v ≠ 0 → v.length = w.length ∧ w.toList ≤ v.toList

private theorem mul_support_of_hasLeading {u v : Word} {a b : MonoidAlgebra R Word}
    (ha : HasLeading u a) (hb : HasLeading v b) {w : Word} (hw : (a*b).coeff w ≠ 0) :
    w.length = (u*v).length ∧ (u*v).toList ≤ w.toList := by
  classical
  have hfactor : ∃ x y, x*y = w ∧ a.coeff x ≠ 0 ∧ b.coeff y ≠ 0 := by
    by_contra! h
    apply hw
    rw [MonoidAlgebra.coeff_mul]
    unfold Finsupp.sum
    apply sum_eq_zero
    intro x hx
    apply sum_eq_zero
    intro y hy
    change (if x*y = w then a.coeff x*b.coeff y else 0) = 0
    split_ifs with hxy
    · rw [h x y hxy (Finsupp.mem_support_iff.mp hx), mul_zero]
    · rfl
  obtain ⟨x,y,rfl,hx,hy⟩ := hfactor
  obtain ⟨hxl,hxo⟩ := ha.support x hx
  obtain ⟨hyl,hyo⟩ := hb.support y hy
  refine ⟨by rw [FreeMonoid.length_mul, FreeMonoid.length_mul, hxl, hyl], ?_⟩
  simp only [FreeMonoid.toList_mul]
  exact append_le_append_of_length_eq hxo hyo hxl.symm

theorem HasLeading.mul {u v : Word} {a b : MonoidAlgebra R Word} (ha : HasLeading u a)
    (hb : HasLeading v b) : HasLeading (u*v) (a*b) := by
  classical
  refine ⟨?_, fun w => mul_support_of_hasLeading ha hb⟩
  rw [MonoidAlgebra.coeff_mul]
  unfold Finsupp.sum
  have hterm (x y : Word) (hx : x ∈ a.coeff.support) (hy : y ∈ b.coeff.support)
      (hxy : x*y = u*v) : x = u ∧ y = v := by
    have hxl := (ha.support x (Finsupp.mem_support_iff.mp hx)).1
    have he := congrArg FreeMonoid.toList hxy
    simp only [FreeMonoid.toList_mul] at he
    have hh := List.append_inj he hxl
    exact ⟨FreeMonoid.toListEquiv.injective hh.1, FreeMonoid.toListEquiv.injective hh.2⟩
  rw [sum_eq_single u]
  · change (∑ y ∈ b.coeff.support, if u*y = u*v then a.coeff u*b.coeff y else 0) = 1
    rw [sum_eq_single v]
    · simp [ha.lead, hb.lead]
    · intro y hy hne
      change (if u*y = u*v then a.coeff u*b.coeff y else 0) = 0
      rw [ite_eq_right (fun h => hne (mul_left_cancel h))]
    · intro h
      simp [Finsupp.notMem_support_iff.mp h]
  · intro x hx hne
    apply sum_eq_zero
    intro y hy
    change (if x*y = u*v then a.coeff x*b.coeff y else 0) = 0
    rw [ite_eq_right (fun h => hne (hterm x y hx hy h).1)]
  · intro h
    simp [Finsupp.notMem_support_iff.mp h]

theorem HasLeading.bracket {u v : Word} {a b : MonoidAlgebra R Word} (ha : HasLeading u a)
    (hb : HasLeading v b) (h : (u*v).toList < (v*u).toList) :
    HasLeading (u*v) (a*b-b*a) := by
  refine ⟨?_, ?_⟩
  · rw [MonoidAlgebra.coeff_sub, Finsupp.sub_apply, (ha.mul hb).lead]
    have hz : (b*a).coeff (u*v) = 0 := by
      by_contra hn
      exact (not_le_of_gt h) (mul_support_of_hasLeading hb ha hn).2
    rw [hz, sub_zero]
  · intro w hw
    by_cases h₁ : (a*b).coeff w = 0
    · have h₂ : (b*a).coeff w ≠ 0 := by
        intro hz
        apply hw
        simp [MonoidAlgebra.coeff_sub, h₁, hz]
      obtain ⟨hl,hle⟩ := mul_support_of_hasLeading hb ha h₂
      simp only [FreeMonoid.length_mul] at hl ⊢
      exact ⟨hl.trans (Nat.add_comm _ _), h.le.trans hle⟩
    · exact mul_support_of_hasLeading ha hb h₁

theorem word_single_hasLeading (w : Word) : HasLeading (R := R) w (MonoidAlgebra.single w 1) := by
  classical
  refine ⟨by simp, fun v hv => ?_⟩
  have he : v = w := by
    by_contra h
    apply hv
    change Finsupp.single w (1 : R) v = 0
    rw [Finsupp.single_apply, ite_eq_right (Ne.symm h)]
  subst v
  exact ⟨rfl, le_rfl⟩

structure StandardSplit (w : List Bool) where
  left : List Bool
  right : List Bool
  joined : w = left ++ right
  leftLyndon : IsLyndon left
  rightLyndon : IsLyndon right
  left_lt_right : left < right
  maximal : ∀ s, s <:+ w → s ≠ w → IsLyndon s → s.length ≤ right.length

noncomputable def chooseStandardSplit (w : List Bool) (h : IsLyndon w) (hw : 1 < w.length) :
    StandardSplit w := Classical.choice (by
  obtain ⟨u,v,hjoin,hu,hv,huv,hm⟩ := h.exists_standard_split hw
  exact ⟨⟨u,v,hjoin,hu,hv,huv,hm⟩⟩)

theorem StandardSplit.left_length_lt {w : List Bool} (s : StandardSplit w) : s.left.length < w.length := by
  have hpos := List.length_pos_iff.mpr s.rightLyndon.1
  have hsum := congrArg List.length s.joined
  simp only [List.length_append] at hsum
  omega

theorem StandardSplit.right_length_lt {w : List Bool} (s : StandardSplit w) : s.right.length < w.length := by
  have hpos := List.length_pos_iff.mpr s.leftLyndon.1
  have hsum := congrArg List.length s.joined
  simp only [List.length_append] at hsum
  omega

/-- The standard bracket of a Lyndon word in the free associative algebra. -/
noncomputable def lyndonBracket (w : List Bool) (h : IsLyndon w) : MonoidAlgebra R Word :=
  if hw : 1 < w.length then
    let s := chooseStandardSplit w h hw
    let a := lyndonBracket s.left s.leftLyndon
    let b := lyndonBracket s.right s.rightLyndon
    a*b-b*a
  else MonoidAlgebra.single (FreeMonoid.ofList w) 1
termination_by w.length
decreasing_by
  · exact s.left_length_lt
  · exact s.right_length_lt

theorem lyndonLeading (w : List Bool) (h : IsLyndon w) :
    HasLeading (FreeMonoid.ofList w) (lyndonBracket (R := R) w h) := by
  rw [lyndonBracket]
  split
  · rename_i hw
    let s := chooseStandardSplit w h hw
    have hl : HasLeading (FreeMonoid.ofList s.left) (lyndonBracket (R := R) s.left s.leftLyndon) :=
      lyndonLeading s.left s.leftLyndon
    have hr : HasLeading (FreeMonoid.ofList s.right) (lyndonBracket (R := R) s.right s.rightLyndon) :=
      lyndonLeading s.right s.rightLyndon
    have ho : (FreeMonoid.ofList s.left * FreeMonoid.ofList s.right).toList <
        (FreeMonoid.ofList s.right * FreeMonoid.ofList s.left).toList := by
      simpa only [FreeMonoid.toList_mul, FreeMonoid.toList_ofList] using
        s.leftLyndon.append_lt_comm s.rightLyndon s.left_lt_right
    change HasLeading (FreeMonoid.ofList w) (lyndonBracket s.left s.leftLyndon * lyndonBracket s.right s.rightLyndon -
      lyndonBracket s.right s.rightLyndon * lyndonBracket s.left s.leftLyndon)
    rw [show FreeMonoid.ofList w = FreeMonoid.ofList s.left * FreeMonoid.ofList s.right by
      simpa only [FreeMonoid.ofList_append] using congrArg FreeMonoid.ofList s.joined]
    exact hl.bracket hr ho
  · exact word_single_hasLeading _
termination_by w.length
decreasing_by
  · exact s.left_length_lt
  · exact s.right_length_lt

/-- The leading word detects the least index in any nonzero finite combination. -/
theorem lyndonBracket_linearIndependent :
    LinearIndependent R (fun w : {w : List Bool // IsLyndon w} => lyndonBracket (R := R) w.val w.property) := by
  classical
  by_contra h
  obtain ⟨s,c,hzero,i,hi,hci⟩ := not_linearIndependent_iff.mp h
  let t := s.filter (fun j => c j ≠ 0)
  let u := t.image Subtype.val
  have ht : t.Nonempty := ⟨i, mem_filter.mpr ⟨hi,hci⟩⟩
  have hu : u.Nonempty := ht.image Subtype.val
  obtain ⟨w,hw,he⟩ := mem_image.mp (min'_mem u hu)
  obtain ⟨hws,hwc⟩ := mem_filter.mp hw
  have hmin (j : {w : List Bool // IsLyndon w}) (hjs : j ∈ s) (hcj : c j ≠ 0) : w.val ≤ j.val := by
    rw [he]
    exact min'_le u _ (mem_image_of_mem _ (mem_filter.mpr ⟨hjs,hcj⟩))
  let lead := FreeMonoid.ofList w.val
  have hz := congrArg (fun z : MonoidAlgebra R Word => z.coeff lead) hzero
  simp only [MonoidAlgebra.coeff_sum, Finset.sum_apply', MonoidAlgebra.coeff_smul_apply,
    MonoidAlgebra.coeff_zero, Finsupp.zero_apply, smul_eq_mul] at hz
  rw [sum_eq_single w] at hz
  · apply hwc
    simpa [lead, (lyndonLeading (R := R) w.val w.property).lead] using hz
  · intro j hjs hjw
    by_cases hcj : c j = 0
    · simp [hcj]
    · have hjlt : w.val < j.val := lt_of_le_of_ne (hmin j hjs hcj) (Ne.symm fun h => hjw (Subtype.ext h))
      have hz' : (lyndonBracket (R := R) j.val j.property).coeff lead = 0 := by
        by_contra hne
        have hle := ((lyndonLeading (R := R) j.val j.property).support lead hne).2
        exact (not_le_of_gt hjlt) (by simpa only [lead, FreeMonoid.toList_ofList] using hle)
      rw [hz', mul_zero]
  · exact fun h => (h hws).elim

end NilpotentActions.WordAlgebra
end

noncomputable section
open scoped Lie
namespace NilpotentActions.WordAlgebra

private theorem append_left_lt (p : List Bool) {u v : List Bool} (h : u < v) : p++u < p++v := by
  change List.Lex (· < ·) _ _
  induction p with
  | nil => exact h
  | cons a p ih => exact List.Lex.cons ih

private theorem append_left_mono (p : List Bool) {u v : List Bool} (h : u ≤ v) : p++u ≤ p++v := by
  rcases lt_or_eq_of_le h with h' | rfl
  · exact (append_left_lt p h').le
  · rfl

private theorem append_right_le (p u : List Bool) : u ≤ u++p := by
  cases p with
  | nil => simp
  | cons a p => simpa only [List.append_nil] using (append_left_lt u
      (show ([] : List Bool) < a::p from List.Lex.nil)).le

private theorem append_right_of_mismatch {u v : List Bool} (h : u < v) (hp : ¬u <+: v)
    (w : List Bool) : u++w < v := by
  change List.Lex (· < ·) u v at h
  induction h with
  | nil => exact (hp List.nil_prefix).elim
  | rel h => exact List.Lex.rel h
  | @cons a u v huv ih =>
    exact List.Lex.cons (ih (fun e => hp (List.cons_prefix_cons.mpr ⟨rfl,e⟩)))

theorem StandardSplit.unique_right {w : List Bool} (s t : StandardSplit w) : s.right = t.right := by
  have hs : s.right <:+ w := ⟨s.left,s.joined.symm⟩
  have ht : t.right <:+ w := ⟨t.left,t.joined.symm⟩
  have h₁ := s.maximal _ ht (fun h => t.right_length_lt.ne (congrArg List.length h)) t.rightLyndon
  have h₂ := t.maximal _ hs (fun h => s.right_length_lt.ne (congrArg List.length h)) s.rightLyndon
  exact (List.suffix_of_suffix_length_le hs ht h₂).eq_of_length_le h₁

theorem StandardSplit.unique_left {w : List Bool} (s t : StandardSplit w) : s.left = t.left := by
  apply List.append_cancel_right (bs := s.right)
  rw [← s.joined,s.unique_right t,← t.joined]

theorem StandardSplit.right_le_suffix {w : List Bool} (s : StandardSplit w)
    {t : List Bool} (ht : t <:+ w) (ht₀ : t ≠ []) (htw : t ≠ w) : s.right ≤ t := by
  have hl := s.right_length_lt
  have hp := List.length_pos_iff.mpr s.rightLyndon.1
  obtain ⟨v,hvw,hvw',hv,hmin,hmax⟩ := exists_standard_suffix w (by omega)
  have hrs : s.right <:+ w := ⟨s.left,s.joined.symm⟩
  have h₁ := hmax _ hrs (fun h => hl.ne (congrArg List.length h)) s.rightLyndon
  have h₂ := s.maximal _ hvw hvw' hv
  have he : s.right = v := (List.suffix_of_suffix_length_le hrs hvw h₁).eq_of_length_le h₂
  rw [he]
  exact hmin t ht ht₀ htw

def IsStandardPair (u v : List Bool) : Prop :=
  ∀ s, s <:+ u++v → s ≠ u++v → IsLyndon s → s.length ≤ v.length

theorem StandardSplit.right_lt_of_not_standard {u v : List Bool} (s : StandardSplit u)
    (hv : IsLyndon v) (h : ¬ IsStandardPair u v) : s.right < v := by
  by_contra! hge
  apply h
  exact (standard_split_iff_suffix_ge hv).2 fun t ht h₀ hw => hge.trans (s.right_le_suffix ht h₀ hw)

theorem standardPair_of_length_le_one {u v : List Bool} (hu : IsLyndon u) (hv : IsLyndon v)
    (h : u.length ≤ 1) : IsStandardPair u v := by
  apply (standard_split_iff_suffix_ge hv).2
  intro t ht ht₀ htu
  have ht' := List.length_pos_iff.mpr ht₀
  exact (htu (ht.eq_of_length_le (by omega))).elim

private def binaryValue : List Bool → ℕ
  | [] => 0
  | b::l => (if b then 2^l.length else 0)+binaryValue l

private theorem binaryValue_lt_pow (l : List Bool) : binaryValue l < 2^l.length := by
  induction l with
  | nil => decide
  | cons b l ih => cases b <;> simp [binaryValue,pow_succ] <;> omega

private theorem binaryValue_strict {u v : List Bool} (h : u < v) (hlen : u.length = v.length) :
    binaryValue u < binaryValue v := by
  change List.Lex (· < ·) _ _ at h
  induction h with
  | nil => simp at hlen
  | @rel a u b v hab =>
    have hlen' : u.length = v.length := by simpa using hlen
    have hu := binaryValue_lt_pow u
    cases a <;> cases b <;> simp [binaryValue] at hab ⊢
    · rw [hlen'] at hu
      omega
    · exact ((show ¬ true < false from by decide) hab).elim
  | @cons a u v h ih =>
    have hlen' : u.length = v.length := by simpa using hlen
    have ht := ih hlen'
    cases a <;> simpa [binaryValue,hlen'] using ht

private def bracketOrder (u v : List Bool) : ℕ × ℕ × ℕ :=
  (u.length+v.length, 2^(u.length+v.length)-binaryValue (u++v),u.length)

private theorem bracketOrder_shorter {u v a b : List Bool} (h : a.length+b.length < u.length+v.length) :
    Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (bracketOrder a b) (bracketOrder u v) :=
  Prod.Lex.left _ _ h

private theorem bracketOrder_greaterWord {u v a b : List Bool}
    (hlen : a.length+b.length = u.length+v.length) (h : u++v < a++b) :
    Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (bracketOrder a b) (bracketOrder u v) := by
  have hb := binaryValue_strict h (by simpa using hlen.symm)
  have hmax := binaryValue_lt_pow (a++b)
  rw [List.length_append,hlen] at hmax
  unfold bracketOrder
  rw [hlen]
  exact Prod.Lex.right _ (Prod.Lex.left _ _ (by omega))

private theorem bracketOrder_sameWord {u v a b : List Bool} (he : a++b = u++v) (ha : a.length < u.length) :
    Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (bracketOrder a b) (bracketOrder u v) := by
  have hlen := congrArg List.length he
  simp only [List.length_append] at hlen
  unfold bracketOrder
  rw [he,hlen]
  exact Prod.Lex.right _ (Prod.Lex.right _ ha)

private theorem jacobi_first_order {u₁ u₂ v w : List Bool} (hu₁ : IsLyndon u₁) (hu₂ : IsLyndon u₂)
    (hlt : u₁ < u₂) (hlen : w.length = u₂.length+v.length) (hw : u₂++v ≤ w) :
    u₁ < w ∧ (u₁++u₂)++v ≤ u₁++w ∧
      Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (bracketOrder u₁ w) (bracketOrder (u₁++u₂) v) := by
  have hp := (append_right_le v u₂).trans hw
  have hlong := append_left_mono u₁ hw
  rw [← List.append_assoc] at hlong
  refine ⟨hlt.trans_le hp,hlong,?_⟩
  rcases lt_or_eq_of_le hlong with hl | he
  · exact bracketOrder_greaterWord (by simp; omega) hl
  · exact bracketOrder_sameWord he.symm (by
      have hpos := List.length_pos_iff.mpr hu₂.1
      simp; omega)

private theorem jacobi_second_forward {u₁ u₂ v w : List Bool} (hu₁ : IsLyndon u₁) (hu₂ : IsLyndon u₂)
    (h : u₁ < u₂) : (u₁++u₂)++v < u₂++w := by
  have hlt := hu₂.append_lt_right hu₁.1 h
  have hnp : ¬ u₁++u₂ <+: u₂ := by
    intro hp
    have hh := hp.length_le
    have hpos := List.length_pos_iff.mpr hu₁.1
    simp only [List.length_append] at hh
    omega
  exact (append_right_of_mismatch hlt hnp v).trans_le (append_right_le w u₂)

private theorem jacobi_second_reverse {u₁ u₂ v w : List Bool} (hu₂ : IsLyndon u₂) (hv : IsLyndon v)
    (h : u₂ < v) (hlen : w.length = u₁.length+v.length) (hw : u₁++v ≤ w) : (u₁++u₂)++v < w++u₂ := by
  have ha := append_left_lt u₁ (hu₂.append_lt_comm hv h)
  simp only [← List.append_assoc] at ha
  exact ha.trans_le (append_le_append_of_length_eq hw le_rfl (by simpa using hlen.symm))

theorem StandardSplit.eq {w : List Bool} (s t : StandardSplit w) : s = t := by
  have hl := s.unique_left t
  have hr := s.unique_right t
  cases s
  cases t
  cases hl
  cases hr
  rfl

section Lie

variable {L : Type*} [LieRing L] (X : Bool → L)

def lyndonValue (w : List Bool) (h : IsLyndon w) : L :=
  if hw : 1 < w.length then
    let s := chooseStandardSplit w h hw
    ⁅lyndonValue s.left s.leftLyndon,lyndonValue s.right s.rightLyndon⁆
  else X (w.head h.1)
termination_by w.length
decreasing_by
  · exact s.left_length_lt
  · exact s.right_length_lt

theorem lyndonValue_split {w : List Bool} (h : IsLyndon w) (s : StandardSplit w) :
    lyndonValue X w h = ⁅lyndonValue X s.left s.leftLyndon,lyndonValue X s.right s.rightLyndon⁆ := by
  have hw : 1 < w.length := by
    have hl := List.length_pos_iff.mpr s.leftLyndon.1
    have hr := s.left_length_lt
    omega
  rw [lyndonValue,dif_pos hw]
  have he := (chooseStandardSplit w h hw).eq s
  exact congrArg (fun t : StandardSplit w =>
    ⁅lyndonValue X t.left t.leftLyndon,lyndonValue X t.right t.rightLyndon⁆) he

def lyndonSpanFrom (n : ℕ) (v : List Bool) : Submodule ℤ L :=
  Submodule.span ℤ {x | ∃ (w : List Bool) (hw : IsLyndon w),
    w.length = n ∧ v ≤ w ∧ lyndonValue X w hw = x}

theorem lyndonSpanFrom_mono {n : ℕ} {v w : List Bool} (h : v ≤ w) :
    lyndonSpanFrom X n w ≤ lyndonSpanFrom X n v := by
  apply Submodule.span_mono
  rintro x ⟨s,hs,hn,hws,rfl⟩
  exact ⟨s,hs,hn,h.trans hws,rfl⟩

private theorem lie_mem_span_right {S : Submodule ℤ L} {B : Set L} {x a : L}
    (ha : a ∈ Submodule.span ℤ B) (h : ∀ b ∈ B, ⁅x,b⁆ ∈ S) : ⁅x,a⁆ ∈ S := by
  induction ha using Submodule.span_induction with
  | mem b hb => exact h b hb
  | zero => simpa using S.zero_mem
  | add b c _ _ hb hc => simpa only [lie_add] using S.add_mem hb hc
  | smul k b _ hb => simpa only [lie_zsmul] using S.smul_mem k hb

set_option maxHeartbeats 600000 in
/-- Brackets of Lyndon values straighten over the integers with a lower lexicographic bound. -/
theorem lyndonSpan (u v : List Bool) (hu : IsLyndon u) (hv : IsLyndon v) (huv : u < v) :
    ⁅lyndonValue X u hu,lyndonValue X v hv⁆ ∈ lyndonSpanFrom X (u.length+v.length) (u++v) := by
  by_cases hstd : IsStandardPair u v
  · let s : StandardSplit (u++v) := ⟨u,v,rfl,hu,hv,huv,hstd⟩
    have he := lyndonValue_split X (hu.append hv huv) s
    change lyndonValue X _ _ = ⁅lyndonValue X u hu,lyndonValue X v hv⁆ at he
    exact Submodule.subset_span ⟨u++v,hu.append hv huv,List.length_append,rfl.le,he⟩
  have hlong : 1 < u.length := by
    by_contra! h
    exact hstd (standardPair_of_length_le_one hu hv h)
  let s := chooseStandardSplit u hu hlong
  have hv' := s.right_lt_of_not_standard hv hstd
  have hu' := s.left_lt_right.trans hv'
  let S := lyndonSpanFrom X (u.length+v.length) (u++v)
  have hsum : u.length = s.left.length+s.right.length := by
    simpa only [List.length_append] using congrArg List.length s.joined
  have hleft := s.left_length_lt
  have hright := s.right_length_lt
  have h₁ : ⁅lyndonValue X s.right s.rightLyndon,lyndonValue X v hv⁆ ∈
      lyndonSpanFrom X (s.right.length+v.length) (s.right++v) :=
    lyndonSpan s.right v s.rightLyndon hv hv'
  have h₂ : ⁅lyndonValue X s.left s.leftLyndon,lyndonValue X v hv⁆ ∈
      lyndonSpanFrom X (s.left.length+v.length) (s.left++v) :=
    lyndonSpan s.left v s.leftLyndon hv hu'
  have hA : ⁅lyndonValue X s.left s.leftLyndon,
      ⁅lyndonValue X s.right s.rightLyndon,lyndonValue X v hv⁆⁆ ∈ S := by
    apply lie_mem_span_right h₁
    rintro _ ⟨w,hw,hl,hle,rfl⟩
    obtain ⟨hsmall,hlex,horder⟩ := jacobi_first_order s.leftLyndon s.rightLyndon s.left_lt_right hl hle
    have horder' : Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (bracketOrder s.left w) (bracketOrder u v) :=
      (congrArg (fun l => bracketOrder l v) s.joined).symm ▸ horder
    rw [← s.joined] at hlex
    have he : s.left.length+w.length = u.length+v.length := by omega
    have hr := lyndonSpan s.left w s.leftLyndon hw hsmall
    rw [he] at hr
    exact lyndonSpanFrom_mono X hlex hr
  have hB : ⁅lyndonValue X s.right s.rightLyndon,
      ⁅lyndonValue X s.left s.leftLyndon,lyndonValue X v hv⁆⁆ ∈ S := by
    apply lie_mem_span_right h₂
    rintro _ ⟨w,hw,hl,hle,rfl⟩
    rcases lt_trichotomy s.right w with h | h | h
    · have hlex := jacobi_second_forward (v := v) (w := w) s.leftLyndon s.rightLyndon s.left_lt_right
      rw [← s.joined] at hlex
      have he : s.right.length+w.length = u.length+v.length := by omega
      have horder := bracketOrder_greaterWord he hlex
      have hr := lyndonSpan s.right w s.rightLyndon hw h
      rw [he] at hr
      exact lyndonSpanFrom_mono X hlex.le hr
    · subst w
      simpa only [lie_self] using S.zero_mem
    · have hlex := jacobi_second_reverse s.rightLyndon hv hv' hl hle
      rw [← s.joined] at hlex
      have he : w.length+s.right.length = u.length+v.length := by omega
      have horder := bracketOrder_greaterWord he hlex
      have hr := lyndonSpan w s.right hw s.rightLyndon h
      rw [he] at hr
      simpa only [lie_skew] using S.neg_mem (lyndonSpanFrom_mono X hlex.le hr)
  rw [lyndonValue_split X hu s, ← sub_eq_of_eq_add (leibniz_lie
    (lyndonValue X s.left s.leftLyndon) (lyndonValue X s.right s.rightLyndon) (lyndonValue X v hv))]
  exact S.sub_mem hA hB
termination_by bracketOrder u v
decreasing_by
  · exact bracketOrder_shorter (Nat.add_lt_add_right (chooseStandardSplit u hu hlong).right_length_lt _)
  · exact bracketOrder_shorter (Nat.add_lt_add_right (chooseStandardSplit u hu hlong).left_length_lt _)
  · exact horder'
  · exact horder
  · exact horder

end Lie

end NilpotentActions.WordAlgebra
end

noncomputable section
open Finset
namespace NilpotentActions.WordAlgebra

def expTrunc {A : Type*} [Ring A] [Module ℚ A] (d : ℕ) (x : A) : A :=
  ∑ k ∈ range (d+1), ((k.factorial : ℚ)⁻¹) • x^k

def logCoefficient (k : ℕ) : ℚ := if k = 0 then 0 else (-1 : ℚ)^(k+1)/(k : ℚ)

def logTrunc {A : Type*} [Ring A] [Module ℚ A] (d : ℕ) (x : A) : A :=
  ∑ k ∈ range (d+1), logCoefficient k • x^k

theorem expTrunc_eq_exp {A : Type*} [Ring A] [Module ℚ A] {d : ℕ} {x : A} (hx : x^(d+1) = 0) :
    expTrunc d x = IsNilpotent.exp x := (IsNilpotent.exp_eq_sum hx).symm

theorem expTrunc_add_of_commute {A : Type*} [Ring A] [_root_.Algebra ℚ A] {d : ℕ} {x y : A}
    (hxy : Commute x y) (hx : x^(d+1) = 0) (hy : y^(d+1) = 0) (hs : (x+y)^(d+1) = 0) :
    expTrunc d (x+y) = expTrunc d x * expTrunc d y := by
  rw [expTrunc_eq_exp hs, expTrunc_eq_exp hx, expTrunc_eq_exp hy]
  exact IsNilpotent.exp_add_of_commute hxy ⟨_,hx⟩ ⟨_,hy⟩

theorem map_expTrunc {A B : Type*} [Ring A] [Ring B] [_root_.Algebra ℚ A] [_root_.Algebra ℚ B]
    (f : A →ₐ[ℚ] B) (d : ℕ) (x : A) : f (expTrunc d x) = expTrunc d (f x) := by
  simp [expTrunc]

theorem map_logTrunc {A B : Type*} [Ring A] [Ring B] [_root_.Algebra ℚ A] [_root_.Algebra ℚ B]
    (f : A →ₐ[ℚ] B) (d : ℕ) (x : A) : f (logTrunc d x) = logTrunc d (f x) := by
  simp [logTrunc]

theorem pow_expTrunc_sub_one_eq_zero {A : Type*} [Ring A] [_root_.Algebra ℚ A] {d : ℕ} {x : A}
    (hx : x^(d+1) = 0) : (expTrunc d x-1)^(d+1) = 0 := by
  let y := ∑ k ∈ range d, (((k+1).factorial : ℚ)⁻¹) • x^k
  have he : expTrunc d x-1 = y*x := by
    unfold expTrunc
    rw [sum_range_succ']
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, add_sub_cancel_right]
    dsimp only [y]
    simp_rw [sum_mul, smul_mul_assoc, pow_succ]
  have hcomm : Commute y x := by
    unfold y
    exact Commute.sum_left _ _ _ fun n _ => (Commute.pow_left rfl n).smul_left _
  rw [he,hcomm.mul_pow,hx,mul_zero]

theorem pow_logTrunc_eq_zero {A : Type*} [Ring A] [_root_.Algebra ℚ A] {d : ℕ} {x : A}
    (hx : x^(d+1) = 0) : (logTrunc d x)^(d+1) = 0 := by
  let y := ∑ k ∈ range d, logCoefficient (k+1) • x^k
  have he : logTrunc d x = y*x := by
    unfold logTrunc
    rw [sum_range_succ']
    simp only [logCoefficient, ite_eq_left rfl, zero_smul, add_zero]
    dsimp only [y,logCoefficient]
    simp_rw [sum_mul, smul_mul_assoc, pow_succ]
    simp
  have hcomm : Commute y x := by
    unfold y
    exact Commute.sum_left _ _ _ fun n _ => (Commute.pow_left rfl n).smul_left _
  rw [he,hcomm.mul_pow,hx,mul_zero]

section DiscreteEvaluation

open PowerSeries
open scoped PowerSeries.WithPiTopology
local instance : UniformSpace ℚ := ⊥
variable {R : Type*} [CommRing R] [_root_.Algebra ℚ R] [UniformSpace R]
  [IsUniformAddGroup R] [T2Space R] [CompleteSpace R] [IsTopologicalRing R] [IsLinearTopology R R]
  [ContinuousSMul ℚ R]

private theorem aeval_eq_truncated_sum {x : R} {d : ℕ} (hx : x^(d+1) = 0)
    (p : PowerSeries ℚ) : PowerSeries.aeval (R := ℚ) (IsNilpotent.isTopologicallyNilpotent ⟨d+1,hx⟩) p =
      ∑ i ∈ range (d+1), coeff i p • x^i := by
  rw [PowerSeries.aeval_eq_sum, tsum_eq_sum]
  intro i hi
  rw [pow_eq_zero_of_le (le_of_not_gt (mem_range.not.mp hi)) hx, smul_zero]

set_option maxHeartbeats 900000 in
private theorem discrete_aeval_subst {x b : R} (hx : IsNilpotent x) (hb : IsNilpotent b)
    {g : PowerSeries ℚ} (hg : PowerSeries.HasSubst g)
    (heval : PowerSeries.aeval (R := ℚ) hx.isTopologicallyNilpotent g = b) (p : PowerSeries ℚ) :
    PowerSeries.aeval (R := ℚ) hx.isTopologicallyNilpotent (PowerSeries.subst g p) =
      PowerSeries.aeval (R := ℚ) hb.isTopologicallyNilpotent p := by
  let f : PowerSeries ℚ →ₐ[ℚ] R := PowerSeries.aeval hx.isTopologicallyNilpotent
  let E := f.comp (PowerSeries.substAlgHom hg)
  have hsubst : Continuous (PowerSeries.substAlgHom hg : PowerSeries ℚ → PowerSeries ℚ) := by
    rw [PowerSeries.substAlgHom_eq_aeval]
    exact PowerSeries.continuous_aeval _
  have hf : Continuous (f : PowerSeries ℚ → R) :=
    PowerSeries.continuous_aeval hx.isTopologicallyNilpotent
  have hE : Continuous E := by
    change Continuous ((f : PowerSeries ℚ → R) ∘ (PowerSeries.substAlgHom hg : PowerSeries ℚ → PowerSeries ℚ))
    exact hf.comp hsubst
  have h₁ := PowerSeries.aeval_unique hE
  have he : E PowerSeries.X = b := by
    change f (PowerSeries.substAlgHom hg PowerSeries.X) = b
    rw [PowerSeries.substAlgHom_X]
    exact heval
  rw [← PowerSeries.coe_substAlgHom hg]
  change E p = _
  rw [← h₁]
  rw [PowerSeries.aeval_eq_sum, PowerSeries.aeval_eq_sum]
  change (∑' n : ℕ, (PowerSeries.coeff n p) • (E PowerSeries.X)^n) = _
  rw [he]

private theorem aeval_expTrunc {x : R} {d : ℕ} (hx : x^(d+1) = 0) :
    PowerSeries.aeval (R := ℚ) (IsNilpotent.isTopologicallyNilpotent ⟨d+1,hx⟩) (PowerSeries.exp ℚ) = expTrunc d x := by
  rw [aeval_eq_truncated_sum hx]
  simp [expTrunc, PowerSeries.coeff_exp]

private theorem aeval_logTrunc {x : R} {d : ℕ} (hx : x^(d+1) = 0) :
    PowerSeries.aeval (R := ℚ) (IsNilpotent.isTopologicallyNilpotent ⟨d+1,hx⟩) (PowerSeries.log ℚ) = logTrunc d x := by
  rw [aeval_eq_truncated_sum hx]
  simp [logTrunc, logCoefficient, PowerSeries.coeff_log]

private theorem expTrunc_logTrunc_comm {x : R} {d : ℕ} (hx : x^(d+1) = 0) :
    expTrunc d (logTrunc d x) = 1+x := by
  rw [← aeval_expTrunc (pow_logTrunc_eq_zero hx),
    ← discrete_aeval_subst (⟨d+1,hx⟩ : IsNilpotent x) (⟨d+1,pow_logTrunc_eq_zero hx⟩ : IsNilpotent (logTrunc d x))
      PowerSeries.HasSubst.log (aeval_logTrunc hx), PowerSeries.subst_exp_log, map_add, map_one]
  simp [PowerSeries.coe_aeval]

private theorem logTrunc_expTrunc_comm {x : R} {d : ℕ} (hx : x^(d+1) = 0) :
    logTrunc d (expTrunc d x-1) = x := by
  have he : PowerSeries.aeval (R := ℚ) (IsNilpotent.isTopologicallyNilpotent ⟨d+1,hx⟩)
      (PowerSeries.exp ℚ-1) = expTrunc d x-1 := by rw [map_sub,map_one,aeval_expTrunc hx]
  rw [← aeval_logTrunc (pow_expTrunc_sub_one_eq_zero hx),
    ← discrete_aeval_subst (⟨d+1,hx⟩ : IsNilpotent x)
      (⟨d+1,pow_expTrunc_sub_one_eq_zero hx⟩ : IsNilpotent (expTrunc d x-1))
      PowerSeries.HasSubst.exp_sub_one he, PowerSeries.subst_log_exp_sub_one]
  simp [PowerSeries.coe_aeval]

end DiscreteEvaluation

/-- The inverse identities are evaluated in the commutative subalgebra generated by one element. -/
theorem expLogTrunc {A : Type*} [Ring A] [_root_.Algebra ℚ A] {d : ℕ} {x : A} (hx : x^(d+1) = 0) :
    expTrunc d (logTrunc d x) = 1+x ∧ logTrunc d (expTrunc d x-1) = x := by
  let B := _root_.Algebra.adjoin ℚ ({x} : Set A)
  letI : UniformSpace ℚ := ⊥
  letI : UniformSpace B := ⊥
  letI : ContinuousSMul ℚ B := ⟨continuous_of_discreteTopology⟩
  let b : B := ⟨x, _root_.Algebra.subset_adjoin (Set.mem_singleton x)⟩
  have hb : b^(d+1) = 0 := Subtype.ext hx
  have h₁ := congrArg B.val (expTrunc_logTrunc_comm hb)
  have h₂ := congrArg B.val (logTrunc_expTrunc_comm hb)
  change B.val (expTrunc d (logTrunc d b)) = _ at h₁
  change B.val (logTrunc d (expTrunc d b-1)) = _ at h₂
  simp only [map_expTrunc, map_logTrunc, map_add, map_sub, map_one] at h₁ h₂
  exact ⟨h₁,h₂⟩

theorem expLogTrunc_augmentation (d : ℕ) {x : Algebra} (hx : StartsAt 1 x) :
    expTrunc d (logTrunc d (truncate d x)) = 1+truncate d x ∧
      logTrunc d (expTrunc d (truncate d x)-1) = truncate d x :=
  expLogTrunc (truncate_augmentation_pow_eq_zero d hx)

end NilpotentActions.WordAlgebra
end

noncomputable section
open Finset
namespace NilpotentActions.WordAlgebra

abbrev WordPair := Word × Word
abbrev PairAlgebra := MonoidAlgebra ℚ WordPair

def pairDegree (w : WordPair) : ℕ := w.1.length+w.2.length

theorem pairDegree_mul (u v : WordPair) : pairDegree (u*v) = pairDegree u+pairDegree v := by
  simp only [pairDegree,Prod.fst_mul,Prod.snd_mul,FreeMonoid.length_mul]
  omega

def PairStartsAt (k : ℕ) (x : PairAlgebra) : Prop :=
  ∀ w : WordPair, pairDegree w < k → x.coeff w = 0

theorem pairStartsAt_zero (x : PairAlgebra) : PairStartsAt 0 x := fun _ h => (Nat.not_lt_zero _ h).elim

theorem PairStartsAt.mono {a b : ℕ} {x : PairAlgebra} (h : PairStartsAt b x) (hab : a ≤ b) : PairStartsAt a x :=
  fun w hw => h w (hw.trans_le hab)

theorem PairStartsAt.mul {a b : ℕ} {x y : PairAlgebra} (hx : PairStartsAt a x) (hy : PairStartsAt b y) :
    PairStartsAt (a+b) (x*y) := by
  classical
  intro w hw
  rw [MonoidAlgebra.coeff_mul]
  unfold Finsupp.sum
  apply sum_eq_zero
  intro u _
  apply sum_eq_zero
  intro v _
  change (if u*v = w then x.coeff u*y.coeff v else 0) = 0
  split_ifs with e
  · have h : pairDegree u+pairDegree v < a+b := by rwa [← pairDegree_mul,e]
    by_cases hu : pairDegree u < a
    · rw [hx u hu,zero_mul]
    · have hv : pairDegree v < b := by omega
      rw [hy v hv,mul_zero]
  · rfl

theorem PairStartsAt.add {k : ℕ} {x y : PairAlgebra} (hx : PairStartsAt k x) (hy : PairStartsAt k y) :
    PairStartsAt k (x+y) := by
  intro w hw
  simp only [MonoidAlgebra.coeff_add,Finsupp.add_apply,hx w hw,hy w hw,add_zero]

theorem pairStartsAt_sum {ι : Type*} (s : Finset ι) {f : ι → PairAlgebra} {k : ℕ}
    (h : ∀ i ∈ s, PairStartsAt k (f i)) : PairStartsAt k (∑ i ∈ s, f i) := by
  classical
  intro w hw
  simp only [MonoidAlgebra.coeff_sum,Finset.sum_apply']
  exact sum_eq_zero fun i hi => h i hi w hw

theorem PairStartsAt.smul {k : ℕ} {x : PairAlgebra} (hx : PairStartsAt k x) (c : ℚ) :
    PairStartsAt k (c • x) := by
  intro w hw
  rw [MonoidAlgebra.coeff_smul_apply,hx w hw,smul_zero]

theorem pairStartsAt_single (w : WordPair) (r : ℚ) : PairStartsAt (pairDegree w) (MonoidAlgebra.single w r) := by
  classical
  intro u hu
  change (Finsupp.single w r) u = 0
  rw [Finsupp.single_apply,ite_eq_right]
  exact fun e => (lt_irrefl _) (e ▸ hu)

/-- The two tensor coordinates share one total-degree cutoff. -/
def pairedTruncation (d : ℕ) : RingCon PairAlgebra where
  r x y := ∀ w, pairDegree w ≤ d → x.coeff w = y.coeff w
  iseqv := ⟨fun _ _ _ => rfl, fun h w hw => (h w hw).symm, fun h k w hw => (h w hw).trans (k w hw)⟩
  add' := by
    intro x y u v hxy huv w hw
    simp only [MonoidAlgebra.coeff_add,Finsupp.add_apply,hxy w hw,huv w hw]
  mul' := by
    intro x y u v hxy huv w hw
    have h₁ : PairStartsAt (d+1) (x-y) := fun w hw => by
      simp [MonoidAlgebra.coeff_sub,hxy w (Nat.le_of_lt_succ hw)]
    have h₂ : PairStartsAt (d+1) (u-v) := fun w hw => by
      simp [MonoidAlgebra.coeff_sub,huv w (Nat.le_of_lt_succ hw)]
    have h₃ := h₁.mul (pairStartsAt_zero u)
    have h₄ := (pairStartsAt_zero y).mul h₂
    have hw' : pairDegree w < d+1 := Nat.lt_succ_of_le hw
    have h₃' := h₃ w (by simpa using hw')
    have h₄' := h₄ w (by simpa using hw')
    have hdr : x*u-y*v = (x-y)*u+y*(u-v) := by noncomm_ring
    have he := congrArg (fun a : PairAlgebra => a.coeff w) hdr
    simp only [MonoidAlgebra.coeff_sub,MonoidAlgebra.coeff_add,Finsupp.sub_apply,Finsupp.add_apply,h₃',h₄',add_zero] at he
    exact sub_eq_zero.mp he

abbrev PairedTruncated (d : ℕ) := (pairedTruncation d).Quotient

def pairTruncate (d : ℕ) : PairAlgebra →+* PairedTruncated d := (pairedTruncation d).mk'

def leftWordPair : Word →* WordPair where
  toFun x := (x,1)
  map_one' := rfl
  map_mul' a b := by simp

def rightWordPair : Word →* WordPair where
  toFun x := (1,x)
  map_one' := rfl
  map_mul' a b := by simp

def leftCopy : Algebra →ₐ[ℚ] PairAlgebra := MonoidAlgebra.mapDomainAlgHom ℚ ℚ leftWordPair

def rightCopy : Algebra →ₐ[ℚ] PairAlgebra := MonoidAlgebra.mapDomainAlgHom ℚ ℚ rightWordPair

def letterWord (b : Bool) : Word := FreeMonoid.of b

def pairLetter (b : Bool) : PairAlgebra :=
  MonoidAlgebra.single (letterWord b,1) 1 + MonoidAlgebra.single (1,letterWord b) 1

def coproduct : Algebra →ₐ[ℚ] PairAlgebra := MonoidAlgebra.lift ℚ PairAlgebra Word (FreeMonoid.lift pairLetter)

theorem coproduct_letter (b : Bool) : coproduct (MonoidAlgebra.single (letterWord b) 1) = pairLetter b := by
  simp [coproduct,letterWord]

def PairPrimitive (x : Algebra) : Prop := coproduct x = leftCopy x+rightCopy x

theorem pairPrimitive_letter (b : Bool) : PairPrimitive (MonoidAlgebra.single (letterWord b) 1) := by
  rw [PairPrimitive,coproduct_letter]
  simp [pairLetter,leftCopy,rightCopy,leftWordPair,rightWordPair]

theorem leftCopy_of (w : Word) : leftCopy (MonoidAlgebra.of ℚ Word w) = MonoidAlgebra.single (w,1) 1 := by
  simp [leftCopy,leftWordPair,MonoidAlgebra.of_apply]

theorem rightCopy_of (w : Word) : rightCopy (MonoidAlgebra.of ℚ Word w) = MonoidAlgebra.single (1,w) 1 := by
  simp [rightCopy,rightWordPair,MonoidAlgebra.of_apply]

theorem commute_copies (x y : Algebra) : Commute (leftCopy x) (rightCopy y) := by
  induction x using MonoidAlgebra.induction_on with
  | of u =>
    induction y using MonoidAlgebra.induction_on with
    | of v =>
      rw [leftCopy_of,rightCopy_of]
      show _ * _ = _ * _
      simp [MonoidAlgebra.single_mul_single]
    | add y z hy hz => rw [map_add]; exact hy.add_right hz
    | smul r y hy => rw [map_smul]; exact hy.smul_right r
  | add x z hx hz => rw [map_add]; exact hx.add_left hz
  | smul r x hx => rw [map_smul]; exact hx.smul_left r

theorem PairPrimitive.bracket {x y : Algebra} (hx : PairPrimitive x) (hy : PairPrimitive y) :
    PairPrimitive (x*y-y*x) := by
  unfold PairPrimitive at hx hy ⊢
  simp only [map_sub,map_mul,hx,hy]
  have h₁ := (commute_copies x y).eq
  have h₂ := (commute_copies y x).eq
  noncomm_ring [h₁,h₂]

theorem coproduct_of_degree (w : Word) : PairStartsAt w.length (coproduct (MonoidAlgebra.of ℚ Word w)) := by
  induction w using FreeMonoid.inductionOn with
  | one => exact pairStartsAt_zero _
  | of b =>
    rw [show MonoidAlgebra.of ℚ Word (FreeMonoid.of b) = MonoidAlgebra.single (letterWord b) 1 by rfl,
      coproduct_letter]
    exact (pairStartsAt_single (letterWord b,1) 1).add (pairStartsAt_single (1,letterWord b) 1)
  | mul u v hu hv =>
    rw [map_mul,map_mul,FreeMonoid.length_mul]
    exact hu.mul hv

private theorem pairedMap_preservesStartsAt (φ : Algebra →ₐ[ℚ] PairAlgebra)
    (hφ : ∀ w : Word, PairStartsAt w.length (φ (MonoidAlgebra.of ℚ Word w)))
    {x : Algebra} {k : ℕ} (hx : StartsAt k x) : PairStartsAt k (φ x) := by
  classical
  have hx' : x = ∑ v ∈ x.coeff.support, x.coeff v • MonoidAlgebra.of ℚ Word v := by
    ext w
    simp only [MonoidAlgebra.coeff_sum,Finset.sum_apply',MonoidAlgebra.coeff_smul_apply,
      MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single, smul_eq_mul,Finsupp.single_apply,
      mul_ite, mul_one, mul_zero, sum_ite_eq',
      Finsupp.mem_support_iff]
    split <;> simp_all
  conv in φ x => rw [hx']
  simp only [map_sum,map_smul]
  apply pairStartsAt_sum
  intro w hw
  have hkw : k ≤ w.length := le_of_not_gt (fun h => (Finsupp.mem_support_iff.mp hw) (hx w h))
  exact ((hφ w).mono hkw).smul _

theorem coproduct_preservesStartsAt {x : Algebra} {k : ℕ} (hx : StartsAt k x) :
    PairStartsAt k (coproduct x) := pairedMap_preservesStartsAt coproduct coproduct_of_degree hx

theorem leftCopy_preservesStartsAt {x : Algebra} {k : ℕ} (hx : StartsAt k x) :
    PairStartsAt k (leftCopy x) := by
  apply pairedMap_preservesStartsAt leftCopy _ hx
  intro w
  rw [leftCopy_of]
  simpa [pairDegree,FreeMonoid.length] using pairStartsAt_single (w,1) 1

theorem rightCopy_preservesStartsAt {x : Algebra} {k : ℕ} (hx : StartsAt k x) :
    PairStartsAt k (rightCopy x) := by
  apply pairedMap_preservesStartsAt rightCopy _ hx
  intro w
  rw [rightCopy_of]
  simpa [pairDegree,FreeMonoid.length] using pairStartsAt_single (1,w) 1

def pairTruncateAlg (d : ℕ) : PairAlgebra →ₐ[ℚ] PairedTruncated d := RingCon.mkₐ ℚ (pairedTruncation d)

def truncateAlg (d : ℕ) : Algebra →ₐ[ℚ] Truncated d := RingCon.mkₐ ℚ (truncation d)

def descendPaired (d : ℕ) (φ : Algebra →ₐ[ℚ] PairAlgebra)
    (hφ : ∀ {x : Algebra} {k : ℕ}, StartsAt k x → PairStartsAt k (φ x)) : Truncated d →ₐ[ℚ] PairedTruncated d :=
  (truncation d).liftₐ ((pairTruncateAlg d).comp φ) (by
    intro x y hxy
    change (pairedTruncation d).mk' (φ x) = (pairedTruncation d).mk' (φ y)
    apply Quotient.sound
    intro w hw
    have hx : StartsAt (d+1) (x-y) := by
      intro u hu
      simp [MonoidAlgebra.coeff_sub,hxy u (Nat.le_of_lt_succ hu)]
    have h := hφ hx w (Nat.lt_succ_of_le hw)
    rw [map_sub,MonoidAlgebra.coeff_sub,Finsupp.sub_apply] at h
    exact sub_eq_zero.mp h)

def coproductTruncated (d : ℕ) : Truncated d →ₐ[ℚ] PairedTruncated d :=
  descendPaired d coproduct (fun {_ _} => coproduct_preservesStartsAt)

def leftCopyTruncated (d : ℕ) : Truncated d →ₐ[ℚ] PairedTruncated d :=
  descendPaired d leftCopy (fun {_ _} => leftCopy_preservesStartsAt)

def rightCopyTruncated (d : ℕ) : Truncated d →ₐ[ℚ] PairedTruncated d :=
  descendPaired d rightCopy (fun {_ _} => rightCopy_preservesStartsAt)

theorem commute_copies_truncated {d : ℕ} (x y : Truncated d) : Commute (leftCopyTruncated d x) (rightCopyTruncated d y) := by
  induction x using Quotient.inductionOn with
  | _ a =>
    induction y using Quotient.inductionOn with
    | _ b => exact (commute_copies a b).map (pairTruncate d)

def PairPrimitiveTruncated {d : ℕ} (x : Truncated d) : Prop :=
  coproductTruncated d x = leftCopyTruncated d x+rightCopyTruncated d x

theorem PairPrimitive.truncate {d : ℕ} {x : Algebra} (hx : PairPrimitive x) : PairPrimitiveTruncated (truncate d x) := by
  change pairTruncate d (coproduct x) = pairTruncate d (leftCopy x)+pairTruncate d (rightCopy x)
  rw [hx,map_add]

theorem coproduct_expTrunc {d : ℕ} {x : Truncated d} (h : PairPrimitiveTruncated x) (hn : x^(d+1) = 0) :
    coproductTruncated d (expTrunc d x) =
      leftCopyTruncated d (expTrunc d x)*rightCopyTruncated d (expTrunc d x) := by
  have hpow (φ : Truncated d →ₐ[ℚ] PairedTruncated d) : (φ x)^(d+1) = 0 := by rw [← map_pow,hn,map_zero]
  simp only [map_expTrunc]
  rw [expTrunc_eq_exp (hpow (coproductTruncated d)), h,
    IsNilpotent.exp_add_of_commute (commute_copies_truncated x x)
      ⟨d+1,hpow (leftCopyTruncated d)⟩ ⟨d+1,hpow (rightCopyTruncated d)⟩,
    ← expTrunc_eq_exp (hpow (leftCopyTruncated d)), ← expTrunc_eq_exp (hpow (rightCopyTruncated d))]

theorem StartsAt.add {k : ℕ} {x y : Algebra} (hx : StartsAt k x) (hy : StartsAt k y) : StartsAt k (x+y) := by
  intro w hw
  simp only [MonoidAlgebra.coeff_add,Finsupp.add_apply,hx w hw,hy w hw,add_zero]

theorem StartsAt.smul {k : ℕ} {x : Algebra} (hx : StartsAt k x) (c : ℚ) : StartsAt k (c • x) := by
  intro w hw
  rw [MonoidAlgebra.coeff_smul_apply,hx w hw,smul_zero]

theorem startsAt_sum {ι : Type*} (s : Finset ι) {f : ι → Algebra} {k : ℕ}
    (h : ∀ i ∈ s, StartsAt k (f i)) : StartsAt k (∑ i ∈ s, f i) := by
  classical
  intro w hw
  simp only [MonoidAlgebra.coeff_sum,Finset.sum_apply']
  exact sum_eq_zero fun i hi => h i hi w hw

theorem startsAt_expTrunc_sub_one (d : ℕ) {a : Algebra} (ha : StartsAt 1 a) :
    StartsAt 1 (expTrunc d a-1) := by
  unfold expTrunc
  rw [sum_range_succ']
  simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,inv_one,one_smul,add_sub_cancel_right]
  exact startsAt_sum _ fun k _ => ((ha.pow (k+1)).mono (by omega)).smul _

theorem startsAt_logTrunc (d : ℕ) {a : Algebra} (ha : StartsAt 1 a) : StartsAt 1 (logTrunc d a) := by
  unfold logTrunc
  apply startsAt_sum
  intro k _
  cases k with
  | zero => simp [StartsAt,logCoefficient]
  | succ k => exact ((ha.pow (k+1)).mono (by omega)).smul _

theorem startsAt_expTrunc_prod_sub_one (d : ℕ) {a b : Algebra} (ha : StartsAt 1 a) (hb : StartsAt 1 b) :
    StartsAt 1 (expTrunc d a*expTrunc d b-1) := by
  let x := expTrunc d a
  let y := expTrunc d b
  change StartsAt 1 (x*y-1)
  have hx := startsAt_expTrunc_sub_one d ha
  have hy := startsAt_expTrunc_sub_one d hb
  rw [show x*y-1 = (x-1)*(y-1)+(x-1)+(y-1) by noncomm_ring]
  exact (((hx.mul hy).mono (by norm_num)).add hx).add hy

theorem PairStartsAt.pow {x : PairAlgebra} {k : ℕ} (hx : PairStartsAt k x) (n : ℕ) :
    PairStartsAt (n*k) (x^n) := by
  induction n with
  | zero => simpa using pairStartsAt_zero (1 : PairAlgebra)
  | succ n ih => rw [Nat.succ_mul,pow_succ]; exact ih.mul hx

theorem pairTruncate_zero_of_startsAt {d : ℕ} {x : PairAlgebra} (hx : PairStartsAt (d+1) x) :
    pairTruncate d x = 0 := by
  change (pairedTruncation d).mk' x = (pairedTruncation d).mk' 0
  apply Quotient.sound
  intro w hw
  simpa using hx w (Nat.lt_succ_of_le hw)

theorem pairTruncate_augmentation_pow_eq_zero (d : ℕ) {x : PairAlgebra} (hx : PairStartsAt 1 x) :
    pairTruncate d x ^ (d+1) = 0 := by
  rw [← map_pow]
  exact pairTruncate_zero_of_startsAt (by simpa using hx.pow (d+1))

theorem primitiveLog {d : ℕ} {a b : Algebra} (ha : StartsAt 1 a) (hb : StartsAt 1 b)
    (hpa : PairPrimitiveTruncated (truncate d a)) (hpb : PairPrimitiveTruncated (truncate d b)) :
    PairPrimitiveTruncated (logTrunc d (expTrunc d (truncate d a)*expTrunc d (truncate d b)-1)) := by
  let x := truncate d a
  let y := truncate d b
  let z := expTrunc d x*expTrunc d y-1
  let z₀ := expTrunc d a*expTrunc d b-1
  let w := logTrunc d z
  let w₀ := logTrunc d z₀
  have hz₀ : StartsAt 1 z₀ := startsAt_expTrunc_prod_sub_one d ha hb
  have hz : truncateAlg d z₀ = z := by
    dsimp only [z₀,z,x,y]
    rw [map_sub,map_mul,map_one,map_expTrunc,map_expTrunc]
    rfl
  have hw : truncateAlg d w₀ = w := by rw [show w₀ = logTrunc d z₀ by rfl,map_logTrunc,hz]
  have hzn : z^(d+1) = 0 := by rw [← hz]; exact truncate_augmentation_pow_eq_zero d hz₀
  have hwn : w^(d+1) = 0 := pow_logTrunc_eq_zero hzn
  have hExp : expTrunc d w = expTrunc d x*expTrunc d y := by
    change expTrunc d (logTrunc d z) = _
    rw [(expLogTrunc hzn).1]
    unfold z
    noncomm_ring
  let p := coproductTruncated d w
  let u := leftCopyTruncated d w
  let v := rightCopyTruncated d w
  have hU : u^(d+1) = 0 := by dsimp only [u]; rw [← map_pow,hwn,map_zero]
  have hV : v^(d+1) = 0 := by dsimp only [v]; rw [← map_pow,hwn,map_zero]
  have hP : p^(d+1) = 0 := by dsimp only [p]; rw [← map_pow,hwn,map_zero]
  have hUV : (u+v)^(d+1) = 0 := by
    have h₀ := startsAt_logTrunc d hz₀
    dsimp only [u,v]
    rw [← hw]
    change (pairTruncate d (leftCopy w₀)+pairTruncate d (rightCopy w₀))^(d+1) = 0
    rw [← map_add]
    exact pairTruncate_augmentation_pow_eq_zero d ((leftCopy_preservesStartsAt h₀).add (rightCopy_preservesStartsAt h₀))
  have he : expTrunc d p = expTrunc d (u+v) := by
    rw [expTrunc_add_of_commute (commute_copies_truncated w w) hU hV hUV]
    change expTrunc d (coproductTruncated d w) =
      expTrunc d (leftCopyTruncated d w)*expTrunc d (rightCopyTruncated d w)
    simp only [← map_expTrunc,hExp,map_mul]
    rw [coproduct_expTrunc hpa (truncate_augmentation_pow_eq_zero d ha),
      coproduct_expTrunc hpb (truncate_augmentation_pow_eq_zero d hb)]
    let l₁ := leftCopyTruncated d (expTrunc d x)
    let l₂ := leftCopyTruncated d (expTrunc d y)
    let r₁ := rightCopyTruncated d (expTrunc d x)
    let r₂ := rightCopyTruncated d (expTrunc d y)
    have hcomm : l₂*r₁ = r₁*l₂ := (commute_copies_truncated (expTrunc d y) (expTrunc d x)).eq
    change (l₁*r₁)*(l₂*r₂) = (l₁*l₂)*(r₁*r₂)
    rw [show (l₁*r₁)*(l₂*r₂) = l₁*(r₁*l₂)*r₂ by noncomm_ring,← hcomm]
    noncomm_ring
  change p = u+v
  rw [← (expLogTrunc hP).2,← (expLogTrunc hUV).2,he]

end NilpotentActions.WordAlgebra
end

noncomputable section
open Finset
namespace NilpotentActions.WordAlgebra

def pairCombine (f : WordPair → Algebra) : PairAlgebra →ₗ[ℚ] Algebra :=
  (Finsupp.linearCombination ℚ f).comp (MonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap

theorem pairCombine_single (f : WordPair → Algebra) (w : WordPair) (c : ℚ) :
    pairCombine f (MonoidAlgebra.single w c) = c • f w := by
  change Finsupp.linearCombination ℚ f (MonoidAlgebra.single w c).coeff = _
  rw [MonoidAlgebra.coeff_single, Finsupp.linearCombination_single]

def wordBasis (w : Word) : Algebra := MonoidAlgebra.single w 1

theorem wordBasis_mul (u v : Word) : wordBasis (u*v) = wordBasis u*wordBasis v := by
  simp [wordBasis,MonoidAlgebra.single_mul_single]

def reversalTerm (w : WordPair) : Algebra := (-1 : ℚ)^w.1.length • wordBasis (w.1.reverse*w.2)

def dynkinTerm (w : WordPair) : Algebra := (w.2.length : ℚ) • reversalTerm w

def reversalMap : PairAlgebra →ₗ[ℚ] Algebra := pairCombine reversalTerm
def dynkinMap : PairAlgebra →ₗ[ℚ] Algebra := pairCombine dynkinTerm

private theorem reversalTerm_mul_left (u v x : Word) (hx : x.length = 1) :
    reversalTerm (u*x,v) = -(wordBasis x.reverse*reversalTerm (u,v)) := by
  simp only [reversalTerm,FreeMonoid.length_mul,hx,pow_succ,FreeMonoid.reverse_mul,mul_assoc,wordBasis_mul,
    mul_smul_comm,mul_neg_one,neg_smul]

private theorem reversalTerm_mul_right (u v x : Word) :
    reversalTerm (u,v*x) = reversalTerm (u,v)*wordBasis x := by
  simp only [reversalTerm,smul_mul_assoc,← wordBasis_mul,mul_assoc]

private theorem dynkinTerm_mul_left (u v x : Word) (hx : x.length = 1) :
    dynkinTerm (u*x,v) = -(wordBasis x.reverse*dynkinTerm (u,v)) := by
  simp only [dynkinTerm,reversalTerm_mul_left u v x hx,smul_neg,mul_smul_comm]

private theorem dynkinTerm_mul_right (u v x : Word) (hx : x.length = 1) :
    dynkinTerm (u,v*x) = dynkinTerm (u,v)*wordBasis x+reversalTerm (u,v)*wordBasis x := by
  simp only [dynkinTerm,reversalTerm_mul_right,FreeMonoid.length_mul,hx,Nat.cast_add,Nat.cast_one,add_smul,
    one_smul,smul_mul_assoc]

private theorem combine_mul_leftLetter (P : PairAlgebra) (b : Bool) :
    reversalMap (P*MonoidAlgebra.single (letterWord b,1) 1) = -(wordBasis (letterWord b)*reversalMap P) ∧
    dynkinMap (P*MonoidAlgebra.single (letterWord b,1) 1) = -(wordBasis (letterWord b)*dynkinMap P) := by
  induction P using MonoidAlgebra.induction_on with
  | of w =>
    rcases w with ⟨u,v⟩
    simp only [MonoidAlgebra.of_apply,MonoidAlgebra.single_mul_single,one_mul,Prod.mk_mul_mk,mul_one,
      reversalMap,dynkinMap,pairCombine_single]
    refine ⟨?_,?_⟩
    · have hr : (letterWord b).reverse = letterWord b := rfl
      simpa only [hr,one_smul] using reversalTerm_mul_left u v (letterWord b) rfl
    · have hr : (letterWord b).reverse = letterWord b := rfl
      simpa only [hr,one_smul] using dynkinTerm_mul_left u v (letterWord b) rfl
  | add P Q hp hq => simp [add_mul,mul_add,hp.1,hp.2,hq.1,hq.2,add_comm]
  | smul c P hp => simp [smul_mul_assoc,mul_smul_comm,hp.1,hp.2,smul_neg]

private theorem combine_mul_rightLetter (P : PairAlgebra) (b : Bool) :
    reversalMap (P*MonoidAlgebra.single (1,letterWord b) 1) = reversalMap P*wordBasis (letterWord b) ∧
    dynkinMap (P*MonoidAlgebra.single (1,letterWord b) 1) =
      dynkinMap P*wordBasis (letterWord b)+reversalMap P*wordBasis (letterWord b) := by
  induction P using MonoidAlgebra.induction_on with
  | of w =>
    rcases w with ⟨u,v⟩
    simp only [MonoidAlgebra.of_apply,MonoidAlgebra.single_mul_single,one_mul,Prod.mk_mul_mk,mul_one,
      reversalMap,dynkinMap,pairCombine_single,one_smul]
    exact ⟨reversalTerm_mul_right u v (letterWord b),dynkinTerm_mul_right u v (letterWord b) rfl⟩
  | add P Q hp hq => simp [add_mul,mul_add,hp.1,hp.2,hq.1,hq.2,add_assoc,add_left_comm,add_comm]
  | smul c P hp => simp [smul_mul_assoc,mul_smul_comm,hp.1,hp.2,smul_add]

def reversalConvolution (w : Word) : Algebra := reversalMap (coproduct (wordBasis w))
def dynkinConvolution (w : Word) : Algebra := dynkinMap (coproduct (wordBasis w))

theorem reversalConvolution_mul_letter (w : Word) (b : Bool) :
    reversalConvolution (w*letterWord b) = reversalConvolution w*wordBasis (letterWord b)-
      wordBasis (letterWord b)*reversalConvolution w := by
  unfold reversalConvolution
  have hl : coproduct (wordBasis (letterWord b)) = pairLetter b := coproduct_letter b
  rw [wordBasis_mul,map_mul,hl,pairLetter,mul_add,map_add,
    (combine_mul_leftLetter _ b).1,(combine_mul_rightLetter _ b).1]
  abel

theorem dynkinConvolution_mul_letter (w : Word) (b : Bool) :
    dynkinConvolution (w*letterWord b) = dynkinConvolution w*wordBasis (letterWord b)-
      wordBasis (letterWord b)*dynkinConvolution w+reversalConvolution w*wordBasis (letterWord b) := by
  unfold dynkinConvolution reversalConvolution
  have hl : coproduct (wordBasis (letterWord b)) = pairLetter b := coproduct_letter b
  rw [wordBasis_mul,map_mul,hl,pairLetter,mul_add,map_add,
    (combine_mul_leftLetter _ b).2,(combine_mul_rightLetter _ b).2]
  abel

theorem wordBasis_one : wordBasis 1 = 1 := rfl

private theorem reverse_one : FreeMonoid.reverse (1 : Word) = 1 := rfl

theorem reversalConvolution_one : reversalConvolution 1 = 1 := by
  rw [reversalConvolution,wordBasis_one,map_one,reversalMap,MonoidAlgebra.one_def,pairCombine_single]
  simp [reversalTerm,reverse_one,wordBasis_one,FreeMonoid.length]

theorem dynkinConvolution_one : dynkinConvolution 1 = 0 := by
  rw [dynkinConvolution,wordBasis_one,map_one,dynkinMap,MonoidAlgebra.one_def,pairCombine_single]
  simp [dynkinTerm,FreeMonoid.length]

theorem reversalConvolution_append_letter (w : Word) (b : Bool) : reversalConvolution (w*letterWord b) = 0 := by
  obtain ⟨l,rfl⟩ : ∃ l, FreeMonoid.ofList l = w := ⟨w.toList,FreeMonoid.ofList_toList w⟩
  induction l using List.reverseRecOn generalizing b with
  | nil =>
    change reversalConvolution ((1 : Word)*letterWord b) = 0
    rw [reversalConvolution_mul_letter,reversalConvolution_one,one_mul,mul_one,sub_self]
  | append_singleton l a ih =>
    change reversalConvolution ((FreeMonoid.ofList l*letterWord a)*letterWord b) = 0
    rw [reversalConvolution_mul_letter,ih a,zero_mul,mul_zero,sub_zero]

theorem dynkinConvolution_letter (b : Bool) : dynkinConvolution (letterWord b) = wordBasis (letterWord b) := by
  simpa [dynkinConvolution_one,reversalConvolution_one] using dynkinConvolution_mul_letter 1 b

open GradedModel (BracketTree)

def tensorBracket : BracketTree → Algebra
  | .x => wordBasis (letterWord false)
  | .y => wordBasis (letterWord true)
  | .bracket a b => tensorBracket a*tensorBracket b-tensorBracket b*tensorBracket a

def letterTree (b : Bool) : BracketTree := if b then .y else .x

theorem tensorBracket_letterTree (b : Bool) : tensorBracket (letterTree b) = wordBasis (letterWord b) := by
  cases b <;> rfl

theorem dynkinConvolution_bracket (w : Word) (hw : 0 < w.length) :
    ∃ t : BracketTree, t.leaves = w.length ∧ tensorBracket t = dynkinConvolution w := by
  obtain ⟨l,rfl⟩ : ∃ l, FreeMonoid.ofList l = w := ⟨w.toList,FreeMonoid.ofList_toList w⟩
  induction l using List.reverseRecOn with
  | nil => simp [FreeMonoid.length] at hw
  | append_singleton l b ih =>
    change ∃ t : BracketTree, t.leaves = (FreeMonoid.ofList l*letterWord b).length ∧
      tensorBracket t = dynkinConvolution (FreeMonoid.ofList l*letterWord b)
    by_cases h₀ : l = []
    · subst l
      refine ⟨letterTree b,by cases b <;> rfl,?_⟩
      simpa only [FreeMonoid.ofList_nil,one_mul,dynkinConvolution_letter] using (tensorBracket_letterTree b)
    have hpos : 0 < (FreeMonoid.ofList l).length := List.length_pos_iff.mpr h₀
    obtain ⟨t,ht,he⟩ := ih hpos
    have hzero : reversalConvolution (FreeMonoid.ofList l) = 0 := by
      cases l using List.reverseRecOn with
      | nil => exact (h₀ rfl).elim
      | append_singleton l b => exact reversalConvolution_append_letter (FreeMonoid.ofList l) b
    refine ⟨.bracket t (letterTree b),?_,?_⟩
    · have hb : (letterTree b).leaves = 1 := by cases b <;> rfl
      simp [BracketTree.leaves,ht,hb,FreeMonoid.length_mul,letterWord,FreeMonoid.length]
    · simp [tensorBracket,tensorBracket_letterTree,he,dynkinConvolution_mul_letter,hzero]

private theorem dynkin_leftCopy (x : Algebra) : dynkinMap (leftCopy x) = 0 := by
  induction x using MonoidAlgebra.induction_on with
  | of w => rw [leftCopy_of,dynkinMap,pairCombine_single]; simp [dynkinTerm,FreeMonoid.length]
  | add x y hx hy => simp [hx,hy]
  | smul c x hx => simp [hx]

theorem dynkinMap_coproduct_of_homogeneous {x : Algebra} {j : ℕ}
    (hx : PairPrimitive x) (hj : ∀ w, x.coeff w ≠ 0 → w.length = j) :
    dynkinMap (coproduct x) = (j : ℚ) • x := by
  have hright (w : Word) (c : ℚ) : dynkinMap (rightCopy (MonoidAlgebra.single w c)) =
      (w.length : ℚ) • MonoidAlgebra.single w c := by
    have hsingle (v : Word) : MonoidAlgebra.single v c = c • MonoidAlgebra.of ℚ Word v := by
      simp [MonoidAlgebra.of_apply, MonoidAlgebra.smul_single]
    rw [hsingle,map_smul,rightCopy_of,dynkinMap,map_smul,pairCombine_single,one_smul]
    simp [dynkinTerm,reversalTerm,reverse_one,wordBasis,MonoidAlgebra.of_apply,mul_comm c,FreeMonoid.length]
  rw [hx,map_add,dynkin_leftCopy,zero_add]
  have he := MonoidAlgebra.sum_coeff_single x
  unfold Finsupp.sum at he
  conv_lhs => rw [← he]
  conv_rhs => rw [← he,Finset.smul_sum]
  rw [map_sum,map_sum]
  apply sum_congr rfl
  intro w hw
  rw [hright,hj _ (Finsupp.mem_support_iff.mp hw)]

theorem primitive_mem_bracket_span {x : Algebra} {j : ℕ} (hj : 0 < j)
    (hx : PairPrimitive x) (hdeg : ∀ w, x.coeff w ≠ 0 → w.length = j) :
    x ∈ Submodule.span ℚ {a | ∃ t : BracketTree, t.leaves = j ∧ tensorBracket t = a} := by
  let S := Submodule.span ℚ {a | ∃ t : BracketTree, t.leaves = j ∧ tensorBracket t = a}
  have hmem : dynkinMap (coproduct x) ∈ S := by
    have he := MonoidAlgebra.sum_coeff_single x
    unfold Finsupp.sum at he
    rw [← he,map_sum,map_sum]
    apply Submodule.sum_mem
    intro w hw
    have hd := hdeg _ (Finsupp.mem_support_iff.mp hw)
    obtain ⟨t,ht,h⟩ := dynkinConvolution_bracket w (hd ▸ hj)
    have heq : MonoidAlgebra.single w (x.coeff w) = x.coeff w • wordBasis w := by
      simp [wordBasis,MonoidAlgebra.smul_single]
    rw [heq,map_smul,map_smul]
    apply Submodule.smul_mem
    change dynkinConvolution w ∈ S
    rw [← h]
    exact Submodule.subset_span ⟨t,ht.trans hd,rfl⟩
  rw [dynkinMap_coproduct_of_homogeneous hx hdeg] at hmem
  have hj' : (j : ℚ) ≠ 0 := by exact_mod_cast hj.ne'
  simpa [smul_smul,hj'] using S.smul_mem (j : ℚ)⁻¹ hmem

end NilpotentActions.WordAlgebra
end
