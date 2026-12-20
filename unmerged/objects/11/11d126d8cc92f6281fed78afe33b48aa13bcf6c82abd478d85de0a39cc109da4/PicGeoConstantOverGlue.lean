import Q484.HeightFull.PicGeoConstantUnitGlue
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

theorem picGeoConstantOverGlue {K : Type} [Field K] (X : Over (Spec (.of K)))
    (R : ∀ Y : Over (Spec (.of K)), (Y ⟶ X) → Γ(Y.left,⊤)ˣ → Prop)
    (nat : ∀ {Y Z : Over (Spec (.of K))} (h : Z ⟶ Y) (g : Y ⟶ X) (a : Γ(Y.left,⊤)ˣ),
      R Y g a → R Z (h ≫ g) (picGeoGlueUnit h.left a))
    (uniq : ∀ {Y : Over (Spec (.of K))} {g : Y ⟶ X} {a c : Γ(Y.left,⊤)ˣ},
      R Y g a → R Y g c → a = c)
    (ex : ∀ t : X.left, ∃ V : X.left.Opens, t ∈ V ∧ ∃ a : Γ(V.toScheme,⊤)ˣ,
      R (Over.mk (V.ι ≫ X.hom)) (Over.homMk V.ι rfl) a) :
    ∃ u : Γ(X.left,⊤)ˣ, ∀ (Y : Over (Spec (.of K))) (g : Y ⟶ X) (a : Γ(Y.left,⊤)ˣ),
      R Y g a → picGeoGlueUnit g.left u = a := by
  let P := fun (T : Scheme.{0}) (f : T ⟶ X.left) (a : Γ(T,⊤)ˣ) =>
    R (Over.mk (f ≫ X.hom)) (Over.homMk f rfl) a
  have pn : ∀ {T V : Scheme.{0}} (h : V ⟶ T) (f : T ⟶ X.left) (a : Γ(T,⊤)ˣ),
      P T f a → P V (h ≫ f) (picGeoGlueUnit h a) := by
    intro T V h f a ha
    let k : Over.mk ((h ≫ f) ≫ X.hom) ⟶ Over.mk (f ≫ X.hom) :=
      Over.homMk h (Category.assoc h f X.hom).symm
    have e : k ≫ (Over.homMk f rfl : Over.mk (f ≫ X.hom) ⟶ X) =
        Over.homMk (h ≫ f) rfl := Over.OverMorphism.ext rfl
    have p := nat k (Over.homMk f rfl) a ha
    rw [e] at p
    exact p
  obtain ⟨u,hu⟩ := picGeoConstantUnitGlue X.left X.hom P pn
    (fun ha hc => uniq ha hc) ex
  refine ⟨u, ?_⟩
  intro Y g a ha
  let k : Over.mk (g.left ≫ X.hom) ⟶ Y :=
    Over.homMk (𝟙 Y.left) ((Category.id_comp Y.hom).trans (Over.w g).symm)
  let canon (T : Scheme) (f : T ⟶ X.left) : Over.mk (f ≫ X.hom) ⟶ X := Over.homMk f rfl
  have e : k ≫ g = canon Y.left g.left := by
    apply Over.OverMorphism.ext
    exact Category.id_comp g.left
  have h : picGeoGlueUnit k.left a = a := by
    apply Units.ext
    change (𝟙 Y.left : Y.left ⟶ Y.left).appTop a.val = a.val
    rw [Scheme.Hom.id_appTop]
    rfl
  have p := nat k g a ha
  rw [e,h] at p
  exact hu Y.left g.left a p

#print axioms picGeoConstantOverGlue
end Q484.HeightFull



