import Q484.HeightFull.ActionMilneModel
import Q484.HeightFull.ActionMilneCoordinate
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




theorem actionPolarProduct (π : T ⟶ C.variety) [IsMonHom π]
    (inc : schemeTorus K Unit ⟶ T)
    (L : Over C.variety.left) (i : Over.mk π.left ⟶ L) [IsOpenImmersion i.left]
    (M : E → Type) [∀ a, AddCommGroup (M a)] [∀ a, Module ℂ (M a)]
    (dim : ∀ a, Module.finrank ℂ (M a) = 1)
    (raw : ∀ a, M a → (Spec (.of ℂ) ⟶ L.left))
    (inj : Function.Injective (fun p : Σ a, M a => raw p.1 p.2))
    (rep : ∀ y : G, ∀ a, mapFieldPoints (L:=ℂ) π y = a →
      ∃ v : M a, v ≠ 0 ∧ y.toMul.left ≫ i.left = raw a v)
    (act : ∀ y : G, ∀ a (v : M a), y.toMul.left ≫ i.left = raw a v →
      ∀ l : ℂˣ, (y + Additive.ofMul (unitPoint K ℂ Unit (fun _ => Additive.ofMul l) ≫ inc)).toMul.left ≫ i.left =
        raw a ((l : ℂ) • v)) :
    ∃ (one : M 0) (mul : ∀ a, M a →ₗ[ℂ] M 0 →ₗ[ℂ] M a),
    (∀ y z : G, ∀ a (v : M a) (w : M 0), y.toMul.left ≫ i.left = raw a v →
      z.toMul.left ≫ i.left = raw 0 w → (y+z).toMul.left ≫ i.left = raw a (mul a v w)) ∧
    ∀ l : ℂˣ, (unitPoint K ℂ Unit (fun _ => Additive.ofMul l) ≫ inc).left ≫ i.left =
      raw 0 ((l : ℂ) • one) := by
  obtain ⟨one,hne,hid⟩ := rep 0 0 (map_zero _)
  obtain ⟨f,hf⟩ := actionMilneCoordinate M dim 0 one hne
  let mul := fun a => (LinearMap.lsmul ℂ (M a)).flip.compl₂ (f 0).toLinearMap
  have axis (l : ℂˣ) : (unitPoint K ℂ Unit (fun _ => Additive.ofMul l) ≫ inc).left ≫ i.left =
      raw 0 ((l : ℂ) • one) := by
    have h := act 0 0 one hid l
    rw [zero_add] at h
    exact h
  refine ⟨one,mul,?_,axis⟩
  intro y z a v w hy hz
  obtain ⟨w',hn,hz'⟩ := rep z _ rfl
  have hw : w ≠ 0 := by
    have heq : (⟨_,w'⟩ : Sigma M) = ⟨0,w⟩ := inj (hz'.symm.trans hz)
    intro hw
    let aux (p : Sigma M) : Prop := p.2 ≠ 0
    have h : aux ⟨_,w'⟩ := hn
    rw [heq] at h
    exact h hw
  let l := Units.mk0 (f 0 w) ((map_ne_zero_iff _ (f 0).injective).mpr hw)
  have hl : (l : ℂ) • one = w := by
    apply (f 0).injective
    rw [map_smul,hf,smul_eq_mul,mul_one]
    rfl
  have heq : z = Additive.ofMul (unitPoint K ℂ Unit (fun _ => Additive.ofMul l) ≫ inc) := by
    apply Additive.toMul.injective
    apply Over.OverMorphism.ext
    apply (cancel_mono i.left).mp
    exact hz.trans ((congrArg (raw 0) hl.symm).trans (axis l).symm)
  rw [heq]
  exact act y a v hy l
#print axioms actionPolarProduct
end Q484.HeightFull
