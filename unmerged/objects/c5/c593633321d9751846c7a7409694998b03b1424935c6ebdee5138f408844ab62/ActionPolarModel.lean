import Q484.HeightFull.ActionThreeOpens
import Q484.HeightFull.ActionPolarKernel
import Q484.HeightFull.ActionPolarFiber
import Q484.HeightFull.ActionPolarProduct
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




structure ActionPolarFrame (L : Over C.variety.left) (zero : C.variety.left ⟶ L.left)
    (U : C.variety.left.Opens)
    (value : ∀ a : E, a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ U → (Spec (.of ℂ) ⟶ L.left)) where
  chart : 𝔸(Unit; U.toScheme) ⟶ L.left
  [imm : IsOpenImmersion chart]
  overEq : chart ≫ L.hom = (𝔸(Unit; U.toScheme) ↘ U.toScheme) ≫ U.ι
  origin : homOfVector (𝟙 U.toScheme) (fun _ : Unit => 0) ≫ chart = U.ι ≫ zero
  eval : ∀ a h, homOfVector (vectorOpenPoint C U a h).left (fun _ : Unit => 1) ≫ chart = value a h

def polarDomain (P : C.variety.left.Opens) (b : Bool) (a : E) : Prop :=
  if b then a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ P else a ≠ 0

theorem actionPolarModel (π : T ⟶ C.variety) [IsMonHom π]
    [GrpObj (Q484.Mixed.schemeTorus K Unit)]
    (e : C.variety.left ⟶ space (Fin 3) K)
    (x : schemePoints C.variety (Over.mk (𝟙 (Spec (.of K))))) (r : E)
    (hr : restrictPoints C.variety (fieldPointArrow K ℂ) x = r) (hn : r ≠ 0)
    (inc : schemeTorus K Unit ⟶ T)
    [hinc : IsMonHom (show Q484.Mixed.schemeTorus K Unit ⟶ T from inc)]
    (hzero : inc ≫ π = 1)
    (ker : ∀ (X : Over (Spec (.of K))) (y : X ⟶ T), y ≫ π = 1 →
      ∃! z : X ⟶ schemeTorus K Unit, z ≫ inc = y)
    (L : Over C.variety.left) (zero : C.variety.left ⟶ L.left)
    (i : Over.mk π.left ⟶ L) [hi : IsOpenImmersion i.left]
    (complement : Set.range i.left = (Set.range zero)ᶜ)
    (charts : ∀ y : C.variety.left, ∃ O : C.variety.left.Opens, y ∈ O ∧ LineChart L zero O)
    (M : E → Type) [∀ a, AddCommGroup (M a)] [∀ a, Module ℂ (M a)]
    (dim : ∀ a, Module.finrank ℂ (M a) = 1)
    (fiber : ∀ a : E, M a ≃ {z : Spec (.of ℂ) ⟶ L.left // z ≫ L.hom = a.toMul.left})
    (zeroEq : ∀ a, (fiber a 0).val = a.toMul.left ≫ zero)
    (act : ∀ y : G, ∀ a (v : M a), y.toMul.left ≫ i.left = (fiber a v).val →
      ∀ l : ℂˣ, (y + Additive.ofMul (unitPoint K ℂ Unit (fun _ => Additive.ofMul l) ≫ inc)).toMul.left ≫ i.left =
        (fiber a ((l : ℂ) • v)).val)
    (I : E → Type) [∀ a, AddCommGroup (I a)] [∀ a, Module ℂ (I a)]
    (tensor : ∀ a, (I a →ₗ[ℂ] ℂ) →ₗ[ℂ] I (a+r) →ₗ[ℂ] M a)
    (P : C.variety.left.Opens) (hP : (0 : E).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ P)
    (frame : ∀ b a, polarDomain (C:=C) P b a → I a ≃ₗ[ℂ] ℂ)
    (param : ∀ a h k, frame false a h ((frame true a k).symm 1) = markedPivotParam e a)
    (frames : ∀ (U : C.variety.left.Opens) (b c : Bool)
      (h : ∀ a : E, a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ U →
        polarDomain (C:=C) P b a ∧ polarDomain (C:=C) P c (a+r)),
      Nonempty (ActionPolarFrame (C:=C) L zero U (fun a ha =>
        (fiber a (tensor a (frame b a (h a ha).1).toLinearMap ((frame c (a+r) (h a ha).2).symm 1))).val))) :
    Nonempty (ActionMilneModel π e r) := by
  obtain ⟨U,A,B,hu,ha,hb,h₀,h₁,_⟩ := actionThreeOpens C x r hr hn P hP
  obtain ⟨u⟩ := frames U false false (fun a => (hu a).mp)
  obtain ⟨v⟩ := frames A true false (fun a => (ha a).mp)
  obtain ⟨w⟩ := frames B false true (fun a h => ((hb a).mp h).symm)
  let raw := fun a (v : M a) => (fiber a v).val
  have inj := actionPolarFiberInj (C:=C) (L:=L) raw (fun a y => (fiber a y).property)
    (fun a _ _ h => (fiber a).injective (Subtype.ext h))
  have rep := actionPolarFiberRep π i complement raw (fun a z hz =>
    ⟨(fiber a).symm ⟨z,hz⟩,congrArg Subtype.val ((fiber a).apply_symm_apply ⟨z,hz⟩)⟩) zeroEq
  obtain ⟨one,mul,prod,axis⟩ := actionPolarProduct π inc L i M dim raw inj rep act
  refine ⟨⟨inc,hinc,lineBase _,actionPolarPullback π inc hzero ker,U,A,B,h₀,h₁,
    fun a h k => (hu a).mpr ⟨h,k⟩,L,zero,i,hi,complement,charts,
    u.chart,u.imm,u.overEq,u.origin,v.chart,v.imm,v.overEq,v.origin,w.chart,w.imm,w.overEq,w.origin,
    M,inferInstance,inferInstance,dim,raw,inj,one,rep,mul,prod,axis,I,fun a => I (a+r),
    inferInstance,inferInstance,(fun a => inferInstance),(fun a => inferInstance),tensor,?_,?_⟩⟩
  · intro a h k
    exact ⟨frame false a ((hu a).mp h).1,frame true a ((ha a).mp k).1,
      (frame false (a+r) ((hu a).mp h).2).symm 1,param a _ _,u.eval a h,v.eval a k⟩
  · intro a h k
    exact ⟨(frame false a ((hu a).mp h).1).toLinearMap,frame false (a+r) ((hu a).mp h).2,
      (frame true (a+r) ((hb a).mp k).1).symm 1,param (a+r) _ _,u.eval a h,w.eval a k⟩
#print axioms actionPolarModel
end Q484.HeightFull
