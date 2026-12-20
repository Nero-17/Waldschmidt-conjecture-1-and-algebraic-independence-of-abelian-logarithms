import Q484.HeightFull.ActualVectorAtlasGroupDense
import Q484.HeightFull.ActualVectorAtlasCorrection

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SemiCartesianMonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.AffineSpace Q484.Geometry
namespace Q484.HeightFull.ActualVectorAtlas
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
variable {K : Type} [Field K] [Algebra K ℂ]
set_option quotPrecheck false
local notation "D₀" => Over (Spec (.of K))
local notation "C₀" => Over.mk (fieldSpecMap K ℂ)

theorem unitVUU {X : D₀} {S : Scheme.{0}} {U V : S.Opens}
    (π : X.left ⟶ S) (i : 𝔸(Unit; U.toScheme) ⟶ X.left)
    (j : 𝔸(Unit; V.toScheme) ⟶ X.left)
    (hj : IsPullback (𝔸(Unit; V.toScheme) ↘ V.toScheme) j V.ι π)
    (e : 𝟙_ D₀ ⟶ X) (m : X ⊗ X ⟶ X)
    (good : (C₀ ⟶ X) → Prop) (dense : ComplexTest good)
    (read : ∀ p : C₀ ⟶ X, good p →
      ∃ (a : (C₀).left ⟶ V.toScheme) (b : (C₀).left ⟶ U.toScheme)
        (u v s t : Γ((C₀).left,⊤)),
        homOfVector a (fun _ : Unit => u) ≫ j = (toUnit C₀ ≫ e).left ∧
        homOfVector a (fun _ : Unit => 0) ≫ j = (toUnit C₀ ≫ e).left ∧
        homOfVector b (fun _ : Unit => v) ≫ i = p.left ∧
        homOfVector b (fun _ : Unit => u + v + s*t) ≫ i =
          (plus m (toUnit C₀ ≫ e) p).left ∧ s = 0) :
    ComplexTest (fun p : C₀ ⟶ X => plus m (toUnit C₀ ≫ e) p = p) := by
  have h (p : C₀ ⟶ X) (hp : good p) : plus m (toUnit C₀ ≫ e) p = p := by
    obtain ⟨a,b,u,v,s,t,hu,hzero,hv,hs,hs₀⟩ := read p hp
    have hu₀ : u = 0 := coord_eq V j π hj a (hu.trans hzero.symm)
    apply Over.OverMorphism.ext
    rw [hu₀,hs₀,zero_mul,zero_add,add_zero] at hs
    exact hs.symm.trans hv
  intro x
  apply closure_mono _ (dense x)
  rintro _ ⟨p,rfl⟩
  exact ⟨⟨p.val,h p.val p.property⟩,rfl⟩
theorem unitVUURead {T S X D : Scheme.{0}} {U V : S.Opens}
    {π : X ⟶ S} {f g : D ⟶ X} {B : D.Opens}
    (i : 𝔸(Unit; U.toScheme) ⟶ X) (j : 𝔸(Unit; V.toScheme) ⟶ X)
    (c : Correction U V π f g B) (z : Γ(B.toScheme,⊤)) (hc : Computes i j c z)
    (a : B.toScheme ⟶ V.toScheme) (b : B.toScheme ⟶ U.toScheme)
    (ha : c.first = .inr a) (hb : c.secondInput = .inl b)
    (s : Γ(B.toScheme,⊤)) (hz : ∃ t, c.value = s*t)
    (r : T ⟶ B.toScheme) (hr : r.appTop s = 0)
    (E P H : T ⟶ X)
    (hf : r ≫ B.ι ≫ f = E) (hg : r ≫ B.ι ≫ g = P)
    (he : homOfVector (r ≫ a) (fun _ : Unit => 0) ≫ j = E)
    (hh : r ≫ homOfVector b (fun _ : Unit => z) ≫ i = H) :
    ∃ (a : T ⟶ V.toScheme) (b : T ⟶ U.toScheme) (u v s t : Γ(T,⊤)),
      homOfVector a (fun _ : Unit => u) ≫ j = E ∧
      homOfVector a (fun _ : Unit => 0) ≫ j = E ∧
      homOfVector b (fun _ : Unit => v) ≫ i = P ∧
      homOfVector b (fun _ : Unit => u + v + s*t) ≫ i = H ∧ s = 0 := by
  obtain ⟨u,v,hu,hv,hz'⟩ := hc
  obtain ⟨t,ht⟩ := hz
  refine ⟨r ≫ a,r ≫ b,r.appTop u,r.appTop v,r.appTop s,r.appTop t,?_,he,?_,?_,hr⟩
  · have h := represented_pre U V i j r c.first u
    rw [hu,hf,ha] at h
    exact h
  · have h := represented_pre U V i j r c.secondInput v
    rw [hv,hg,hb] at h
    exact h
  · have h := represented_pre U V i j r (.inl b) z
    rw [← map_mul,← map_add,← map_add,← ht,← hz']
    exact h.trans hh

#print axioms unitVUURead
#print axioms unitVUU
end
end Q484.HeightFull.ActualVectorAtlas
