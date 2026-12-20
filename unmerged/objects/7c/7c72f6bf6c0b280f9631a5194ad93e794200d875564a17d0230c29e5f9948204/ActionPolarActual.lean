import Q484.HeightFull.ActionPolarHomFrame
import Q484.HeightFull.ActionPolarKernelScale
import Q484.HeightFull.ActionPolarKernelSquare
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

structure ActionPolarLine (π : T ⟶ C.variety) [IsMonHom π]
    [GrpObj (Q484.Mixed.schemeTorus K Unit)]
    (e : C.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e] (b : K) (x : BK) where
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
  basis : ∀ a, M a ≃ₗ[ℂ] ℂ
  vec : ∀ a : E, (M a →ₗ[ℂ] M (a + restrictPoints C.variety (fieldPointArrow K ℂ) x)) ≃
      {z : Spec (.of ℂ) ⟶ L.left // z ≫ L.hom = a.toMul.left}
  zeroEq : ∀ a, (vec a 0).val = a.toMul.left ≫ zero
  scalar : ∀ y : G, ∀ a v, y.toMul.left ≫ i.left = (vec a v).val →
      ∀ l : ℂˣ, (y.toMul * (unitPoint K ℂ Unit (fun _ => Additive.ofMul l) ≫ inc)).left ≫ i.left =
        (vec a ((l : ℂ) • v)).val
  trivial : ∀ (U : C.variety.left.Opens) (s t : Bool),
    U ≤ (if s then actionPolarOpen e b else actionPolarAway C 0) →
    U ≤ (if t then ((pointTranslation x).left ⁻¹ᵁ actionPolarOpen e b) else actionPolarAway C (-x)) →
    ActionPolarHomChart L zero (restrictPoints C.variety (fieldPointArrow K ℂ) x) basis vec U
      (polarGenerator e s) (polarGenerator e t)

theorem actionPolarActual [CharZero K] (π : T ⟶ C.variety) [IsMonHom π]
    [GrpObj (Q484.Mixed.schemeTorus K Unit)]
    (e : C.variety.left ⟶ space (Fin 3) K)
    [IsClosedImmersion e] (g₂ g₃ : K)
    [(((markedShort g₂ g₃).baseChange K).baseChange ℂ).toAffine.IsElliptic]
    (u : C.pointsOver ℂ ≃+ (((markedShort g₂ g₃).baseChange K).baseChange ℂ).Point)
    (rep : ∀ y : C.pointsOver ℂ, ∃ P : ellipticTriple (((markedShort g₂ g₃).baseChange K).baseChange ℂ),
      tripleToAffine (((markedShort g₂ g₃).baseChange K).baseChange ℂ) P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i hi j)

    (x : BK) (D : ActionPolarLine π e (-g₃/4) x) :
    Nonempty (ActionPolarSource π e (-g₃/4) x) := by
  letI := D.hi
  letI := D.hinc
  letI := D.add
  letI := D.modu
  let r := restrictPoints C.variety (fieldPointArrow K ℂ) x
  obtain ⟨hz,ker⟩ := actionPolarKernelSquare (C:=C) π D.inc D.sq
  obtain ⟨nat,atOne,overEq,free,compat⟩ := actionPolarKernelScale (C:=C) π D.inc hz ker
  have hp : ∀ a : E, a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ actionPolarV C x (actionPolarOpen e (-g₃/4)) →
      polarGenerator e true a ≠ 0 := by
    intro a ha
    unfold polarGenerator
    split
    · rename_i hk
      rw [← actionPolarEval e (-g₃/4) u rep a ha.1]
      apply actionPolarNonzero e (-g₃/4) u rep _ _ a ha.1 hk.2
      · change algebraMap K ℂ (algebraMap K K 0) = 0
        simp
      · change algebraMap K ℂ (algebraMap K K (-g₃/4)) = _
        simp
    · exact one_ne_zero
  have h0 : ∀ a : E, polarGenerator e false a = 1 := by intro a; simp [polarGenerator]
  have hu := actionPolarHomFrame D.L D.zero r D.basis D.vec (actionPolarU C x)
    (polarGenerator e false) (polarGenerator e false) (fun a _ => by rw [h0]; exact one_ne_zero)
    (D.trivial _ false false inf_le_left inf_le_right)
  have hv := actionPolarHomFrame D.L D.zero r D.basis D.vec (actionPolarV C x (actionPolarOpen e (-g₃/4)))
    (polarGenerator e true) (polarGenerator e false) hp (D.trivial _ true false inf_le_left inf_le_right)
  have hw := actionPolarHomFrame D.L D.zero r D.basis D.vec (actionPolarW C x (actionPolarOpen e (-g₃/4)))
    (polarGenerator e false) (polarGenerator e true) (fun a _ => by rw [h0]; exact one_ne_zero)
    (D.trivial _ false true inf_le_right inf_le_left)
  simp only [h0,div_one] at hu hv hw
  refine ⟨{ inc := D.inc, hinc := D.hinc, scale := fun _ z y => y * (z ≫ D.inc),
            nat := nat, atOne := atOne, overEq := overEq, free := free, compat := compat,
            L := D.L, zero := D.zero, i := D.i, hi := D.hi, complement := D.complement,
            fiber := actionPolarHomFiber D.L r D.basis D.vec, zeroEq := ?_, scalar := ?_,
            unitFrame := hu.some, dualFrame := hv.some, shiftedFrame := hw.some }⟩
  · intro a
    change (D.vec a (actionPolarHomCoord (D.basis a) (D.basis (a+r)) 0)).val = _
    rw [map_zero]
    exact D.zeroEq a
  · intro y a v hy l
    change _ = (D.vec a (actionPolarHomCoord (D.basis a) (D.basis (a+r)) ((l:ℂ)*v))).val
    rw [← smul_eq_mul (l:ℂ) v,map_smul]
    exact D.scalar y a (actionPolarHomCoord (D.basis a) (D.basis (a+r)) v) hy l

#print axioms actionPolarActual
end Q484.HeightFull
