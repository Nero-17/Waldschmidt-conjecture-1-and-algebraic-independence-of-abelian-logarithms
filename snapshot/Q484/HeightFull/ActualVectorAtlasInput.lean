import Q484.HeightFull.ActualVectorAtlasGlue

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.AffineSpace
namespace Q484.HeightFull.ActualVectorAtlas
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
variable {S X D E T : Scheme.{0}} (U V : S.Opens)
local notation "I₀" => (U ⊓ V : S.Opens)

abbrev Input (D : Scheme.{0}) := (D ⟶ U.toScheme) ⊕ (D ⟶ V.toScheme)

def foot : Input U V D → (D ⟶ S)
  | .inl p => p ≫ U.ι
  | .inr q => q ≫ V.ι

def restrictInput (a : T ⟶ D) : Input U V D → Input U V T
  | .inl p => .inl (a ≫ p)
  | .inr q => .inr (a ≫ q)

def transition (d : Γ((I₀).toScheme,⊤)) : Input U V T → Input U V T → Γ(T,⊤) → Prop
  | .inl _, .inl _, c => c = 0
  | .inr _, .inr _, c => c = 0
  | .inl p, .inr q, c => ∃ x : T ⟶ (I₀).toScheme,
      x ≫ (I₀).ι = p ≫ U.ι ∧ x ≫ (I₀).ι = q ≫ V.ι ∧ c = x.appTop d
  | .inr q, .inl p, c => ∃ x : T ⟶ (I₀).toScheme,
      x ≫ (I₀).ι = p ≫ U.ι ∧ x ≫ (I₀).ι = q ≫ V.ι ∧ c = -x.appTop d

variable (i : 𝔸(Unit; U.toScheme) ⟶ X) (j : 𝔸(Unit; V.toScheme) ⟶ X)

def represented : Input U V D → Γ(D,⊤) → (D ⟶ X)
  | .inl p, z => homOfVector p (fun _ : Unit => z) ≫ i
  | .inr q, z => homOfVector q (fun _ : Unit => z) ≫ j

theorem represented_pre (a : T ⟶ D) (p : Input U V D) (z : Γ(D,⊤)) :
    represented U V i j (restrictInput U V a p) (a.appTop z) =
      a ≫ represented U V i j p z := by
  cases p <;> simp only [restrictInput,represented,← Category.assoc,pullCoord]

theorem represented_foot (a : T ⟶ D) (p : Input U V D) :
    foot U V (restrictInput U V a p) = a ≫ foot U V p := by
  cases p <;> simp only [restrictInput,foot,Category.assoc]

variable (π : X ⟶ S)
    (hi : IsPullback (𝔸(Unit; U.toScheme) ↘ U.toScheme) i U.ι π)
    (hj : IsPullback (𝔸(Unit; V.toScheme) ↘ V.toScheme) j V.ι π)

include hi hj in
theorem readInput (p : Input U V D) (r : D ⟶ X) (h : foot U V p = r ≫ π) :
    ∃ z : Γ(D,⊤), represented U V i j p z = r := by
  cases p with
  | inl p =>
    obtain ⟨z,hz⟩ := readChart U π i hi p r h
    refine ⟨z,?_⟩
    simpa only [represented,Category.id_comp,Scheme.Hom.id_appTop,CommRingCat.id_apply]
      using hz (𝟙 D)
  | inr q =>
    obtain ⟨z,hz⟩ := readChart V π j hj q r h
    refine ⟨z,?_⟩
    simpa only [represented,Category.id_comp,Scheme.Hom.id_appTop,CommRingCat.id_apply]
      using hz (𝟙 D)

theorem coord_eq (U : S.Opens) (i : 𝔸(Unit; U.toScheme) ⟶ X) (π : X ⟶ S)
    (hi : IsPullback (𝔸(Unit; U.toScheme) ↘ U.toScheme) i U.ι π)
    (p : T ⟶ U.toScheme) {z w : Γ(T,⊤)}
    (h : homOfVector p (fun _ : Unit => z) ≫ i = homOfVector p (fun _ : Unit => w) ≫ i) :
    z = w := by
  have e : homOfVector p (fun _ : Unit => z) = homOfVector p (fun _ : Unit => w) := by
    apply hi.hom_ext
    · rw [homOfVector_over,homOfVector_over]
    · exact h
  have he := congrArg (fun g : T ⟶ 𝔸(Unit; U.toScheme) => g.appTop (coord U.toScheme ())) e
  simpa only [homOfVector_appTop_coord] using he

theorem both (p : T ⟶ U.toScheme) (q : T ⟶ V.toScheme) (h : p ≫ U.ι = q ≫ V.ι) :
    ∃ x : T ⟶ (I₀).toScheme, x ≫ (I₀).ι = p ≫ U.ι ∧ x ≫ (I₀).ι = q ≫ V.ι := by
  have hr : Set.range (p ≫ U.ι) ⊆ Set.range (I₀).ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨y,rfl⟩
    constructor
    · exact (p y).property
    · rw [h]
      exact (q y).property
  exact ⟨IsOpenImmersion.lift (I₀).ι _ hr,IsOpenImmersion.lift_fac _ _ _,
    (IsOpenImmersion.lift_fac _ _ hr).trans h⟩

include hi hj in
theorem inputDelta (d : Γ((I₀).toScheme,⊤))
    (glue : picGeoGlueFirst U V ≫ i = second U V d ≫ j)
    (p q : Input U V T) (z w : Γ(T,⊤))
    (h : foot U V p = foot U V q)
    (e : represented U V i j p z = represented U V i j q w) :
    transition U V d p q (w-z) := by
  cases p <;> cases q <;> simp only [foot,represented,transition] at h e ⊢
  · rename_i p q
    obtain rfl := (cancel_mono U.ι).mp h
    exact sub_eq_zero.mpr (coord_eq U i π hi p e).symm
  · rename_i p q
    obtain ⟨x,hx,hy⟩ := both U V p q h
    have hw := coord_eq V j π hj q (e.symm.trans (changeChart U V d i j glue x p q hx hy z))
    exact ⟨x,hx,hy,by rw [hw]; abel⟩
  · rename_i q p
    obtain ⟨x,hx,hy⟩ := both U V p q h.symm
    have hz := coord_eq V j π hj q (e.trans (changeChart U V d i j glue x p q hx hy w))
    exact ⟨x,hx,hy,by rw [hz]; abel⟩
  · rename_i p q
    obtain rfl := (cancel_mono V.ι).mp h
    exact sub_eq_zero.mpr (coord_eq V j π hj p e).symm

#print axioms inputDelta
#print axioms readInput
end
end Q484.HeightFull.ActualVectorAtlas
