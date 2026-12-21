import Q484.HeightFull.ActualVectorAtlasCorrection
import Q484.HeightFull.ActualVectorAtlasLaw

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.AffineSpace
namespace Q484.HeightFull.ActualVectorAtlas
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
variable {S X R : Scheme.{0}} (U V : S.Opens)
local notation "I₀" => (U ⊓ V : S.Opens)

def productBase (π : X ⟶ S) (σ : S ⟶ R) (add : pullback σ σ ⟶ S) :
    pullback (π ≫ σ) (π ≫ σ) ⟶ S :=
  pullback.lift (pullback.fst (π ≫ σ) (π ≫ σ) ≫ π)
    (pullback.snd (π ≫ σ) (π ≫ σ) ≫ π)
    (by rw [Category.assoc,Category.assoc,pullback.condition]) ≫ add

variable (π : X ⟶ S) (σ : S ⟶ R)
local notation "D₀" => pullback (π ≫ σ) (π ≫ σ)
local notation "f₀" => pullback.fst (π ≫ σ) (π ≫ σ)
local notation "g₀" => pullback.snd (π ≫ σ) (π ≫ σ)

theorem addOnProduct (d : Γ((I₀).toScheme,⊤))
    (i : 𝔸(Unit; U.toScheme) ⟶ X) (j : 𝔸(Unit; V.toScheme) ⟶ X)
    (hi : IsPullback (𝔸(Unit; U.toScheme) ↘ U.toScheme) i U.ι π)
    (hj : IsPullback (𝔸(Unit; V.toScheme) ↘ V.toScheme) j V.ι π)
    (glue : picGeoGlueFirst U V ≫ i = second U V d ≫ j)
    (add : pullback σ σ ⟶ S) {P Q : Type} (B : P → (D₀).Opens) (C : Q → (D₀).Opens)
    (cover : iSup (Sum.elim B C) = ⊤)
    (p : ∀ k, (B k).toScheme ⟶ U.toScheme) (q : ∀ l, (C l).toScheme ⟶ V.toScheme)
    (hp : ∀ k, p k ≫ U.ι = (B k).ι ≫ productBase π σ add)
    (hq : ∀ l, q l ≫ V.ι = (C l).ι ≫ productBase π σ add)
    (c : ∀ k, Correction U V π f₀ g₀ (B k)) (e : ∀ l, Correction U V π f₀ g₀ (C l))
    (left : ∀ k l (T : Scheme.{0}) (a : T ⟶ (B k).toScheme) (b : T ⟶ (B l).toScheme),
      a ≫ (B k).ι = b ≫ (B l).ι → Corrects d (c k) (c l) a b 0)
    (right : ∀ k l (T : Scheme.{0}) (a : T ⟶ (C k).toScheme) (b : T ⟶ (C l).toScheme),
      a ≫ (C k).ι = b ≫ (C l).ι → Corrects d (e k) (e l) a b 0)
    (cross : ∀ k l (T : Scheme.{0}) (a : T ⟶ (B k).toScheme) (b : T ⟶ (C l).toScheme),
      a ≫ (B k).ι = b ≫ (C l).ι → ∀ x : T ⟶ (I₀).toScheme,
      x ≫ (I₀).ι = (a ≫ p k) ≫ U.ι → Corrects d (c k) (e l) a b (x.appTop d)) :
    ∃ (m : D₀ ⟶ X) (z : ∀ k, Γ((B k).toScheme,⊤)) (w : ∀ l, Γ((C l).toScheme,⊤)),
      m ≫ π = productBase π σ add ∧
      (∀ k, Computes i j (c k) (z k) ∧
        (B k).ι ≫ m = homOfVector (p k) (fun _ : Unit => z k) ≫ i) ∧
      (∀ l, Computes i j (e l) (w l) ∧
        (C l).ι ≫ m = homOfVector (q l) (fun _ : Unit => w l) ≫ j) := by
  choose z hz using fun k => computePatch i j hi hj (c k)
  choose w hw using fun l => computePatch i j hi hj (e l)
  have a₁ : ∀ k l (T : Scheme.{0}) (a : T ⟶ (B k).toScheme) (b : T ⟶ (B l).toScheme),
      a ≫ (B k).ι = b ≫ (B l).ι → a.appTop (z k) = b.appTop (z l) := by
    intro k l T a b h
    simpa only [add_zero] using (correctedDelta i j hi hj d glue (c k) (c l)
      (hz k) (hz l) a b h 0 (left k l T a b h)).symm
  have a₂ : ∀ k l (T : Scheme.{0}) (a : T ⟶ (C k).toScheme) (b : T ⟶ (C l).toScheme),
      a ≫ (C k).ι = b ≫ (C l).ι → a.appTop (w k) = b.appTop (w l) := by
    intro k l T a b h
    simpa only [add_zero] using (correctedDelta i j hi hj d glue (e k) (e l)
      (hw k) (hw l) a b h 0 (right k l T a b h)).symm
  obtain ⟨m,hm,hm₁,hm₂⟩ := glueLaw U V d π i j hi hj glue (productBase π σ add)
    B C cover p q hp hq z w a₁ a₂ (fun k l T a b h x hx =>
      correctedDelta i j hi hj d glue (c k) (e l) (hz k) (hw l) a b h _
        (cross k l T a b h x hx))
  exact ⟨m,z,w,hm,fun k => ⟨hz k,hm₁ k⟩,fun l => ⟨hw l,hm₂ l⟩⟩

#print axioms addOnProduct
end
end Q484.HeightFull.ActualVectorAtlas
