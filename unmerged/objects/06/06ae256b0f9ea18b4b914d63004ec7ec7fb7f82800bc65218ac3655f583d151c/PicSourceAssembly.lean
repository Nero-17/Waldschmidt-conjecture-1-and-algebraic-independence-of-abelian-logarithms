import Q484.HeightFull.PicSourceIdeal
import Q484.HeightFull.PicSourceFrame
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical
open Q484.AddChange Q484.AddSection Q484.Local CategoryTheory.Limits
open Q484.Projection.ProjectiveChart AlgebraicGeometry.AffineSpace
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
variable {K F : Type} [Field K] [Field F]
    {C : AbelianVariety K} {T : Over (Spec (CommRingCat.of K))} [GrpObj T]
    [IsCommMonObj T]
    [Algebra K F] [Algebra K ℂ] [Algebra F ℂ] [IsScalarTower K F ℂ]
local notation "E" => schemePoints C.variety (Over.mk (fieldSpecMap K ℂ))
local notation "G" => schemePoints T (Over.mk (fieldSpecMap K ℂ))
open Q484.Height.IntegralTorus
local notation "H" => schemePoints C.variety (Over.mk (fieldSpecMap K F))
local notation "V" => schemePoints T (Over.mk (fieldSpecMap K F))

open Q484.Height Q484.Height.MarkedUnit Filter Topology






open Q484.AddGraph Q484.Main Q484.Curve WeierstrassCurve.Projective

open Q484.Height.MarkedProjection

local notation "BK" => schemePoints C.variety (Over.mk (𝟙 (Spec (CommRingCat.of K))))

attribute [local instance] sectionAlgebra

structure PicSourceLine (π : T ⟶ C.variety) [IsMonHom π]
    [GrpObj (Q484.Mixed.schemeTorus K Unit)]
    (e : C.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e] (x : BK) where
  inc : schemeTorus K Unit ⟶ T
  [hinc : IsMonHom (show Q484.Mixed.schemeTorus K Unit ⟶ T from inc)]
  sq : IsPullback inc (lineBase _) π (1 : Over.mk (𝟙 _) ⟶ C.variety)
  L : Over C.variety.left
  zero : C.variety.left ⟶ L.left
  i : Over.mk π.left ⟶ L
  [hi : IsOpenImmersion i.left]
  complement : Set.range i.left = (Set.range zero)ᶜ
  M : E → Type
  [add : ∀ a, AddCommGroup (M a)]
  [modu : ∀ a, Module ℂ (M a)]
  vec : ∀ a : E, (M a →ₗ[ℂ] M (a + restrictPoints C.variety (fieldPointArrow K ℂ) x)) ≃
      {z : Spec (.of ℂ) ⟶ L.left // z ≫ L.hom = a.toMul.left}
  zeroEq : ∀ a, (vec a 0).val = a.toMul.left ≫ zero
  bilinear : ActionPolarBilinear (C:=C) π inc L i
    (restrictPoints C.variety (fieldPointArrow K ℂ) x) M vec
  frame : C.variety.left.Opens → (∀ a : E, M a) → Prop
  away : ∀ a : E, a ≠ 0 → M a ≃ₗ[ℂ] ℂ
  awayFrame : ∀ basis : ∀ a : E, M a ≃ₗ[ℂ] ℂ,
    (∀ a h, basis a = away a h) →
    frame (actionPolarAway C 0) (fun a => (basis a).symm 1)
  principal : ∀ (W : C.variety.left.Opens) (f : Γ((vectorOpen C W).left, ⊤))
    (hw : W ≤ e ⁻¹ᵁ U K 1), (0 : E).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ W →
    Ideal.span ({(vectorOpenLE C hw).left.appTop (vectorOpenPivotRatio e 0),
      (vectorOpenLE C hw).left.appTop (vectorOpenPivotRatio e 2)} :
      Set Γ((vectorOpen C W).left, ⊤)) = Ideal.span ({f} : Set Γ((vectorOpen C W).left, ⊤)) →
    ∃ b : M 0 ≃ₗ[ℂ] ℂ, ∀ basis : ∀ a : E, M a ≃ₗ[ℂ] ℂ,
      basis 0 = b → (∀ a h, basis a = away a h) →
      frame W (fun a => (basis a).symm (picSourceGenerator C W f a))
  hom : ∀ (basis : ∀ a : E, M a ≃ₗ[ℂ] ℂ)
    (V Z : C.variety.left.Opens) (p q : E → ℂ),
    frame V (fun a => (basis a).symm (p a)) → frame Z (fun a => (basis a).symm (q a)) →
    ∀ U : C.variety.left.Opens, U ≤ V → U ≤ ((pointTranslation x).left ⁻¹ᵁ Z) →
      ActionPolarHomChart L zero (restrictPoints C.variety (fieldPointArrow K ℂ) x) basis vec U p q

theorem picSourceAssembly {π : T ⟶ C.variety} [IsMonHom π]
    [GrpObj (Q484.Mixed.schemeTorus K Unit)]
    {e : C.variety.left ⟶ space (Fin 3) K} [IsClosedImmersion e] {x : BK}
    (D : PicSourceLine π e x) : Nonempty (ActionPicBundle π e x) := by
  classical
  letI := D.hinc
  letI := D.hi
  letI := D.add
  letI := D.modu
  refine ⟨{ inc := D.inc, sq := D.sq, L := D.L, zero := D.zero, i := D.i,
            complement := D.complement, M := D.M, vec := D.vec, zeroEq := D.zeroEq,
            bilinear := D.bilinear, ideal := picSourceIdeal (C:=C) e,
            plane := picSourceIdeal_plane (C:=C) e, localBasis := ?_ }⟩
  intro W f hw ho hf
  rw [picSourceIdeal_plane (C:=C) e W hw] at hf
  obtain ⟨b, hb⟩ := D.principal W f hw ho hf
  let basis : ∀ a : E, D.M a ≃ₗ[ℂ] ℂ := fun a =>
    if h : a = 0 then h.symm ▸ b else D.away a h
  have ha : ∀ a h, basis a = D.away a h := by
    intro a h
    exact dif_neg h
  have h₀ : basis 0 = b := by simp [basis]
  have hA := D.awayFrame basis ha
  have hW := hb basis h₀ ha
  exact ⟨basis, picSourceTrivial D.L D.zero x basis D.vec W f
    (D.hom basis _ _ (fun _ => 1) (fun _ => 1) hA hA)
    (D.hom basis _ _ (fun _ => 1) (picSourceGenerator C W f) hA hW)
    (D.hom basis _ _ (picSourceGenerator C W f) (fun _ => 1) hW hA)
    (D.hom basis _ _ (picSourceGenerator C W f) (picSourceGenerator C W f) hW hW)⟩

#print axioms picSourceAssembly
end Q484.HeightFull
