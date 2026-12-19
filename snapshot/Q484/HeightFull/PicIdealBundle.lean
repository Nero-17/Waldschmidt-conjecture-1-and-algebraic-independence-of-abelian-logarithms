import Q484.HeightFull.PicPrincipal
import Q484.HeightFull.PicBilinear
import Q484.HeightFull.PicIdealSection
import Q484.HeightFull.PicSourceAssembly
import Q484.HeightFull.ActionPicLines

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical
open Q484.AddChange Q484.AddSection Q484.Local CategoryTheory.Limits
open Q484.Projection.ProjectiveChart AlgebraicGeometry.AffineSpace
open Q484.Height.IntegralTorus Q484.Height Q484.Height.MarkedUnit
open Q484.AddGraph Q484.Main Q484.Curve Q484.Height.MarkedProjection
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency true
variable {K : Type} [Field K] [Algebra K ℂ]
    {C : AbelianVariety K} {T : Over (Spec (CommRingCat.of K))} [GrpObj T]
    [IsCommMonObj T]
local notation "E" => schemePoints C.variety (Over.mk (fieldSpecMap K ℂ))
local notation "G" => schemePoints T (Over.mk (fieldSpecMap K ℂ))
local notation "BK" => schemePoints C.variety (Over.mk (𝟙 (Spec (CommRingCat.of K))))
attribute [local instance] sectionAlgebra

theorem picIdealBundle
    {π : T ⟶ C.variety} [IsMonHom π]
    [GrpObj (Q484.Mixed.schemeTorus K Unit)]
    (e : C.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e] (x : BK)
    (a b : K) (he : e ≫ projection (Fin 3) K = C.variety.hom)
    (image : Set.range e = ↑(vectorCubicSet a b))
    (origin : (0 : E).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ actionPolarOpen e b)
    (regular : ∀ V : C.variety.left.Opens, ∀ h : V ≤ actionPolarOpen e b,
      (0 : E).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ V →
      IsDomain Γ((vectorOpen C V).left, ⊤) ∧
      (vectorOpenLE C h).left.appTop (actionPolarParam e b) ≠ 0)
    (inc : schemeTorus K Unit ⟶ T)
    [hinc : IsMonHom (show Q484.Mixed.schemeTorus K Unit ⟶ T from inc)]
    (sq : IsPullback inc (lineBase _) π (1 : Over.mk (𝟙 _) ⟶ C.variety))
    (L : Over C.variety.left) (zero : C.variety.left ⟶ L.left)
    (i : Over.mk π.left ⟶ L) [hi : IsOpenImmersion i.left]
    (complement : Set.range i.left = (Set.range zero)ᶜ)
    (vec : ∀ a : E, (ℂ →ₗ[ℂ] ℂ) ≃ {z : Spec (.of ℂ) ⟶ L.left // z ≫ L.hom = a.toMul.left})
    (zeroEq : ∀ a, (vec a 0).val = a.toMul.left ≫ zero)
    (scalar : ∀ y : G, ∀ (a : E) (v : ℂ →ₗ[ℂ] ℂ),
      y.toMul.left ≫ i.left = (vec a v).val → ∀ l : ℂˣ,
      (y.toMul * (unitPoint K ℂ Unit (fun _ => Additive.ofMul l) ≫ inc)).left ≫ i.left =
        (vec a ((l : ℂ) • v)).val)
    (hom : ∀ (basis : E → ℂ ≃ₗ[ℂ] ℂ)
      (V Z : C.variety.left.Opens) (p q : E → ℂ),
      picIdealFrame e b V (fun a => (basis a).symm (p a)) →
      picIdealFrame e b Z (fun a => (basis a).symm (q a)) →
      ∀ U : C.variety.left.Opens, U ≤ V → U ≤ ((pointTranslation x).left ⁻¹ᵁ Z) →
        ActionPolarHomChart (M:=fun _ => ℂ) L zero
          (restrictPoints C.variety (fieldPointArrow K ℂ) x) basis vec U p q) :
    Nonempty (ActionPicBundle π e x) := by
  let away := fun (a : E) (_ : a ≠ 0) => LinearEquiv.refl ℂ ℂ
  obtain ⟨bil⟩ := picBilinearOfScalar π inc L zero i complement
    (restrictPoints C.variety (fieldPointArrow K ℂ) x) (fun _ => ℂ)
    (fun _ => LinearEquiv.refl ℂ ℂ) vec zeroEq scalar
  refine picSourceAssembly (π:=π) (e:=e) (x:=x)
    { inc := inc, hinc := hinc, sq := sq, L := L, zero := zero, i := i, hi := hi,
      complement := complement, M := fun _ => ℂ, vec := vec, zeroEq := zeroEq,
      bilinear := bil, frame := picIdealFrame e b, away := away,
      awayFrame := ?_, principal := ?_, hom := hom }
  · intro basis agree
    refine Or.inl ⟨rfl,?_⟩
    intro y hy
    have ne := (actionPolarAwayMem C 0 y).mp hy
    rw [map_zero] at ne
    change (basis y).symm 1 = 1
    rw [agree y ne]
    rfl
  intro W f hw ho hf
  have mem : (0 : E).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ W ⊓ actionPolarOpen e b := ⟨ho,origin⟩
  obtain ⟨domain,hn⟩ := regular _ inf_le_right mem
  letI := domain
  exact picPrincipalOfIdeal (M:=fun _ => ℂ) (Module.finrank_self ℂ) away
    (picIdealFrame e b) W f (picIdealLocal e b W)
    (picIdealSection e b a (actionPolarRingCubic e a b he image) hw mem f hf hn)

#print axioms picIdealBundle
end Q484.HeightFull
