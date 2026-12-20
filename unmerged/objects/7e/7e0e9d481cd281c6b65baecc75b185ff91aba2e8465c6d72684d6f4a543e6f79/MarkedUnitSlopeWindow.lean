import Q484.HeightFull.MarkedUnitFourBound

namespace Q484.Height.MarkedUnit
variable {G L : Type} [AddCommGroup G] [NormedField L]

open scoped Classical in
noncomputable def slopeWindow (q : G) (d : Fin 3 → G) : Finset G :=
  {0,q,-q} ∪ Finset.univ.biUnion (fun i => {d i, -d i, q-d i, -(q-d i)})

def fourEstimate (Z : G → L) (R : ℝ) (u v q : G) : Prop :=
  ‖Z u + Z v + Z q - Z (u+v+q)‖ ≤ 4 * Real.sqrt (3*R) ∧
  (∀ [IsUltrametricDist L], ‖Z u + Z v + Z q - Z (u+v+q)‖ ≤ Real.sqrt R)

theorem slopeWindowBound (u v q : G) (d : Fin 3 → G)
    (X Z : G → L) (M : G → G → L) (R : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hq : q ≠ 0) (ht : u+v+q ≠ 0)
    (hinj : Function.Injective d) (ha : ∀ i, d i ≠ 0) (hb : ∀ i, d i ≠ q)
    (hs : ∀ x y, validPair {0} x y →
      M x y ^ 2 = X x + X y + X (x+y) ∧ M x y = Z (x+y) - Z x - Z y)
    (hX : ∀ x, x = 0 ∨ x = u ∨ x = v ∨ x = u+v →
      ∀ a ∈ slopeWindow q d, x+a ≠ 0 → ‖X (x+a)‖ ≤ R) :
    fourEstimate Z R u v q := by
  classical
  obtain ⟨b,hm,h₁,h₂,h₃,_,h⟩ := fourBoundChoice {0} (Finset.univ.image d) u v q X Z M R
    (by simpa using hu) (by simpa using hv) (by simpa using hq) (by simpa using ht)
    (by
      intro a h
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      simp [ha i, sub_eq_zero, (hb i).symm])
    (by rw [Finset.card_image_of_injective _ hinj]; simp) hs
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hm
  have hd : d i ∈ slopeWindow q d := Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,by simp⟩)
  have he : q-d i ∈ slopeWindow q d := Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,by simp⟩)
  have hz : (0 : G) ∈ slopeWindow q d := by simp [slopeWindow]
  have hq' : q ∈ slopeWindow q d := by simp [slopeWindow]
  have fixed (a : G) (hmem : a ∈ slopeWindow q d) (hne : a ≠ 0) : ‖X a‖ ≤ R := by
    simpa using hX 0 (by simp) a hmem (by simpa using hne)
  apply h
  · simpa using hX u (by simp) 0 hz (by simpa using hu)
  · simpa using hX v (by simp) 0 hz (by simpa using hv)
  · exact fixed q hq' hq
  · exact hX _ (by simp) q hq' ht
  · exact fixed _ hd (ha i)
  · exact fixed _ he (by simpa using h₁.2.1)
  · exact hX u (by simp) _ hd (by simpa using h₂.2.2)
  · exact hX v (by simp) _ he (by simpa using h₃.2.2)

theorem slopeWindowBoth (u v q : G) (d : Fin 3 → G)
    (X Z : G → L) (M : G → G → L) (R : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hq : q ≠ 0) (ht : u+v+q ≠ 0)
    (hinj : Function.Injective d) (ha : ∀ i, d i ≠ 0) (hb : ∀ i, d i ≠ q)
    (hs : ∀ x y, validPair {0} x y →
      M x y ^ 2 = X x + X y + X (x+y) ∧ M x y = Z (x+y) - Z x - Z y)
    (hX : ∀ x, x = 0 ∨ x = u ∨ x = v ∨ x = u+v →
      ∀ a ∈ slopeWindow q d, x+a ≠ 0 → ‖X (x+a)‖ ≤ R ∧ ‖X (-(x+a))‖ ≤ R) :
    fourEstimate Z R u v q ∧ fourEstimate Z R (-u) (-v) (-q) := by
  refine ⟨slopeWindowBound u v q d X Z M R hu hv hq ht hinj ha hb hs
    (fun x hx a hm hn => (hX x hx a hm hn).1),?_⟩
  have neg := slopeWindowBound u v q d (fun x => X (-x)) (fun x => Z (-x))
    (fun x y => M (-x) (-y)) R hu hv hq ht hinj ha hb ?_ (fun x hx a hm hn => (hX x hx a hm hn).2)
  · simpa only [fourEstimate,neg_add] using neg
  · intro x y h
    have hp : validPair {0} (-x) (-y) := by
      simpa only [validPair, Finset.mem_singleton, ← neg_add, neg_eq_zero] using h
    simpa only [neg_add] using hs _ _ hp

theorem slopeWindowCross (u v q : G) (d : Fin 3 → G)
    (X Z : G → L) (M : G → G → L) (R : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hq : q ≠ 0) (ht : u+v-q ≠ 0)
    (hinj : Function.Injective d) (ha : ∀ i, d i ≠ 0) (hb : ∀ i, d i ≠ q)
    (hs : ∀ x y, validPair {0} x y →
      M x y ^ 2 = X x + X y + X (x+y) ∧ M x y = Z (x+y) - Z x - Z y)
    (hX : ∀ x, x = 0 ∨ x = u ∨ x = v ∨ x = u+v →
      ∀ a ∈ slopeWindow q d, x+a ≠ 0 → ‖X (x+a)‖ ≤ R ∧ ‖X (-(x+a))‖ ≤ R) :
    fourEstimate Z R u v (-q) ∧ fourEstimate Z R (-u) (-v) q := by
  classical
  have hw : slopeWindow (-q) (fun i => -d i) = slopeWindow q d := by
    ext a
    simp only [slopeWindow,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,
      Finset.mem_biUnion,neg_neg,show ∀ i, -q - -d i = -(q-d i) by intro i; abel]
    constructor
    · rintro (h|⟨i,hi,h⟩)
      · exact Or.inl (by tauto)
      · exact Or.inr ⟨i,hi,by tauto⟩
    · rintro (h|⟨i,hi,h⟩)
      · exact Or.inl (by tauto)
      · exact Or.inr ⟨i,hi,by tauto⟩
  simpa only [neg_neg] using slopeWindowBoth u v (-q) (fun i => -d i) X Z M R hu hv
    (neg_ne_zero.mpr hq) (by rwa [← sub_eq_add_neg])
    (fun _ _ h => hinj (neg_injective h)) (fun i => neg_ne_zero.mpr (ha i))
    (fun i h => hb i (neg_injective h)) hs (by rw [hw]; exact hX)

#print axioms slopeWindowCross
#print axioms slopeWindowBoth
end Q484.Height.MarkedUnit

