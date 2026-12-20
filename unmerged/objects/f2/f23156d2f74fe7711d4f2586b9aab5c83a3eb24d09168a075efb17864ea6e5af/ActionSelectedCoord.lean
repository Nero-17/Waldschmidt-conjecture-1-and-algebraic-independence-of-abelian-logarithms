import Q484.HeightFull.ActionMilneModel
import Q484.HeightFull.ActionMilneIdentity
import Q484.HeightFull.ActionMilneUnitSpan
import Q484.HeightFull.SchemeFrames
import Q484.HeightFull.ActionMilneIdeals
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





theorem actionSelectedCoord (π : T ⟶ C.variety) [IsMonHom π]
    [GrpObj (Q484.Mixed.schemeTorus K Unit)]
    (e : C.variety.left ⟶ space (Fin 3) K) (r : E)
    (m : ActionMilneModel π e r)
    (mulC : ∀ a b : Additive ℂˣ, unitPoint K ℂ Unit (fun _ => a+b) ≫ m.inc =
      (unitPoint K ℂ Unit (fun _ => a) ≫ m.inc) * (unitPoint K ℂ Unit (fun _ => b) ≫ m.inc)) :
    let pC := mapFieldPoints (L:=ℂ) π
    ∃ (coord : (Spec (.of ℂ) ⟶ m.L.left) → ℂ)
    (vinj : ∀ y z : G, pC y = pC z → coord (y.toMul.left ≫ m.i.left) = coord (z.toMul.left ≫ m.i.left) →
      y.toMul.left ≫ m.i.left = z.toMul.left ≫ m.i.left)
    (nz : ∀ y : G, coord (y.toMul.left ≫ m.i.left) ≠ 0)
    (linear : ∀ y : G, ∃ c : ℂ, ∀ z : G, pC z = 0 →
      coord ((y+z).toMul.left ≫ m.i.left) = c * coord (z.toMul.left ≫ m.i.left))
    (axis : ∀ l : ℂˣ, coord ((unitPoint K ℂ Unit (fun _ => Additive.ofMul l) ≫ m.inc).left ≫ m.i.left) = l)
    (pos : ∀ a : E, ∀ h : a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ m.Uₐ, ∀ k : a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ m.U₀,
      coord (homOfVector (vectorOpenPoint C m.Uₐ a h).left (fun _ : Unit => 1) ≫ m.eU) =
      coord (homOfVector (vectorOpenPoint C m.U₀ a k).left (fun _ : Unit => 1) ≫ m.eV) * markedPivotParam e a)
    (neg : ∀ a : E, ∀ h : a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ m.Uₐ, ∀ k : a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ m.U₁,
      coord (homOfVector (vectorOpenPoint C m.Uₐ a h).left (fun _ : Unit => 1) ≫ m.eU) * markedPivotParam e (a+r) =
      coord (homOfVector (vectorOpenPoint C m.U₁ a k).left (fun _ : Unit => 1) ≫ m.eW)), True := by
  intro pC
  letI := m.hinc
  letI := m.inst3
  letI := m.inst7
  letI := m.inst11
  letI := m.inst15
  letI := m.inst19
  letI := m.inst20
  letI := m.inst32
  letI := m.inst33
  letI := m.inst34
  letI := m.inst35


  have hid : (0 : G).toMul.left ≫ m.i.left = m.raw 0 m.one := by
    have hm := mulC 0 0
    rw [zero_add] at hm
    have hu : (0 : G).toMul = unitPoint K ℂ Unit (fun _ => Additive.ofMul (1 : ℂˣ)) ≫ m.inc := by
      apply mul_left_cancel (a := unitPoint K ℂ Unit (fun _ => Additive.ofMul (1 : ℂˣ)) ≫ m.inc)
      change _ * 1 = _
      rw [mul_one]
      exact hm
    rw [hu,m.axis,Units.val_one,one_smul]
  have hne : m.one ≠ 0 := by
    obtain ⟨v,hv,eq⟩ := m.rep 0 0 (map_zero _)
    have eqv : (⟨0,v⟩ : Sigma m.M) = ⟨0,m.one⟩ := m.inj (eq.symm.trans hid)
    have h : v = m.one := eq_of_heq (Sigma.mk.inj eqv).2
    exact h ▸ hv
  obtain ⟨f,hf⟩ := actionMilneCoordinate m.M m.dim 0 m.one hne
  have sections := action_local_sections π m.i m.complement m.charts
  have rep : ∀ a, ∃ (v : m.M a) (y : G), v ≠ 0 ∧ y.toMul.left ≫ m.i.left = m.raw a v := by
    intro a
    obtain ⟨x,hx⟩ := local_section_surjective (fieldSpecMap K ℂ) π sections a.toMul
    let y : G := Additive.ofMul x
    have hy : mapFieldPoints (L:=ℂ) π y = a := Additive.toMul.injective hx
    obtain ⟨v,hv,eq⟩ := m.rep y a hy
    exact ⟨v,y,hv,eq⟩
  have hu := actionMilneUnitSpan m.M m.raw m.inj (fun y : G => y.toMul.left ≫ m.i.left)
    f rep m.one hid m.mul m.prod

  obtain ⟨coord,hcoord⟩ := actionMilneExtend m.M m.raw m.inj f
  choose vec nvec ev using fun y : G => m.rep y (pC y) rfl
  choose point _ ev0 using fun z : G => fun h : pC z = 0 => m.rep z 0 h
  refine ⟨coord,?_,?_,?_,?_,?_,?_,trivial⟩
  · intro y z he h
    obtain ⟨v,_,hv⟩ := m.rep y (pC z) he
    rw [hv,ev z,hcoord,hcoord] at h
    rw [hv,ev z,(f _).injective h]
  · intro y
    rw [ev y,hcoord]
    exact (map_ne_zero_iff (f _) (f _).injective).mpr (nvec y)
  · intro y
    refine ⟨f _ (vec y),?_⟩
    intro z hz
    rw [m.prod y z _ _ _ (ev y) (ev0 z hz),hcoord,ev0 z hz,hcoord]
    exact actionLineRight (f 0) (f _) m.one hf (m.mul _) (hu _) _ _
  · intro l
    rw [m.axis,hcoord,map_smul,hf,smul_eq_mul,mul_one]
  · intro a h k
    obtain ⟨old,new,b,value,hu',hv⟩ := m.pos a h k
    rw [hu',hv,hcoord,hcoord]
    refine actionMilnePos (m.tensor a) (f a) old.toLinearMap new.toLinearMap b _ (actionCartierDual old new _ ?_)
    apply old.injective
    rw [value,map_smul,old.apply_symm_apply,smul_eq_mul,mul_one]
  · intro a h k
    obtain ⟨d,eval,new,value,hu',hw⟩ := m.neg a h k
    rw [hu',hw,hcoord,hcoord]
    refine actionMilneNeg (m.tensor a) (f a) d (eval.symm 1) new _ ?_
    apply eval.injective
    rw [value,map_smul,eval.apply_symm_apply,smul_eq_mul,mul_one]
#print axioms actionSelectedCoord
end Q484.HeightFull
