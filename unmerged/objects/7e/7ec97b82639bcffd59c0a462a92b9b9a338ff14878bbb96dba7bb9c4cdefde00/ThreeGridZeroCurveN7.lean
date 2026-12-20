import Q484.MixedSlots.ThreeGridDInverseN7
import Q484.MixedSlots.ThreeGridManyRegularN6
import Q484.MixedSlots.ThreeGridProjectionN6
import Q484.MixedSlots.ThreeGridBetaCurve
namespace Q484.ChartPhysical
open Q484.Crystal Q484.JointCrystal
open scoped PeriodPair
set_option maxHeartbeats 1600000
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ}

theorem threeGridZeroCurveN7 (E : WeierstrassCurve F)
    (card : Nat.card {P : E.toAffine.Point // N • P = 0} = N^2)
    (pos : 0 < N) (T : E.toAffine.Point) (ht : N • T = 0) (nt : T ≠ 0) :
    ∃ values : Fin 3 → F, ∀ (φ : F →+* ℂ) (L : PeriodPair)
    (π : ℂ →+ (E.map φ).toAffine.Point)
    (ker : ∀ u, π u = 0 ↔ u ∈ L.lattice)
    (param : ∀ u ∉ L.lattice,
      let x := ℘[L] u - (E.map φ).b₂ / 12
      let y := (℘'[L] u - (E.map φ).a₁*x - (E.map φ).a₃) / 2
      ∃ hn : (E.map φ).toAffine.Nonsingular x y, π u = .some x y hn)
    (η : L.lattice.toAddSubgroup →+ ℂ)
    (shift : ∀ u ∉ L.lattice, ∀ v : L.lattice.toAddSubgroup,
      tracePeriodZeta L (u+v.val) = tracePeriodZeta L u + η v)
    (r : E.toAffine.Point →+ (E.map φ).toAffine.Point)
    (inj : Function.Injective r)
    (xy : ∀ P, P ≠ 0 → ∀ a, affineCoords (E.map φ).toAffine (r P) a = φ (affineCoords E.toAffine P a))
    (z : E.toAffine.Point → ℂ)
    (hz : ∀ P, N • P = 0 → π (z P) =
      r P)
    (v : L.lattice.toAddSubgroup), v.val = N • z T →
      ∀ i : Fin 3, φ (values i) =
        ![η v / (N:ℂ) - tracePeriodZeta L (z T), ℘[L] (z T), ℘'[L] (z T)] i := by
  obtain ⟨β,hβ⟩ := threeGridBetaCurve E card pos T ht nt
  refine ⟨![β, affineCoords E.toAffine T false + E.b₂ / 12,
    2 * affineCoords E.toAffine T true + E.a₁ * affineCoords E.toAffine T false + E.a₃], ?_⟩
  intro φ L π ker param η shift r inj xy z hz v hv i
  have hm : z T ∉ L.lattice := by
    intro h
    exact nt (inj ((hz T ht).symm.trans (((ker _).mpr h).trans (map_zero r).symm)))
  obtain ⟨hx,_,hy⟩ := entry75LocalCoords (E.map φ) π L param (z T) hm
  have he := hx.self_of_nhds.2
  rw [hz T ht,xy T nt,WeierstrassCurve.map_b₂] at he
  rw [hz T ht,xy T nt,xy T nt] at hy
  fin_cases i
  · exact hβ φ L π ker param η shift r inj xy z hz v hv
  · change φ (affineCoords E.toAffine T false + E.b₂ / 12) = ℘[L] (z T)
    rw [map_add,map_div₀,map_ofNat,he,sub_add_cancel]
  · change φ (2 * affineCoords E.toAffine T true + E.a₁ * affineCoords E.toAffine T false + E.a₃) =
      ℘'[L] (z T)
    simp only [map_add,map_mul,map_ofNat]
    exact hy

#print axioms threeGridZeroCurveN7
end Q484.ChartPhysical

namespace Q484.ChartPhysical
open Q484.Crystal Q484.Crystal.NeroFirstCopy Q484.MixedSlots Q484.JointCrystal Q484.Height
open scoped Classical Matrix

theorem threeGridZeroG2N7 {F : Type} [Field F] (φ : F →+* ℂ)
    (E : WeierstrassCurve F) (L : PeriodPair) (hg : φ (E.c₄ / 12) = L.g₂) :
    φ (E.c₄ / 24) = L.g₂ / 2 := by
  rw [← hg]
  simp only [map_div₀, map_ofNat]
  ring

theorem threeGridZeroDirectionsN7 {I J K L : Type} [Field K] [Field L] [Algebra K L]
    [DecidableEq L] [Algebra L ℂ] {d : ℕ} (e : Coord I J ≃ Fin d)
    {E : Label I J → WeierstrassCurve.Affine K} (betti : ∀ i, CurveBetti (E i) L)
    (aux : Fin 6 ≃ Fin 3 × Fin 2)
    (hi : ∀ i, LinearIndependent ℝ ![(betti i).Λ (1,0),(betti i).Λ (0,1)])
    (δ : ℂ) (Ω₀ : Label I J → Matrix (Fin 2) (Fin 2) ℂ)
    (hΩ : ∀ i, IsUnit (Ω₀ i).det)
    (htan : (receiveMatrix e δ (fun i => δ • (Ω₀ i)⁻¹)).det ≠ 0)
    (hper : ∀ i, Ω₀ i = threeShiftPeriods (E := fun _ => E i)
      (fun _ => betti i) (fun _ => hi i) 0) :
    let D := receiveMatrix e δ (fun i => δ • (Ω₀ i)⁻¹)
    threeGridManyZN6 betti aux (threeGridSlotN6 e) = (fun i => threeGridDReadN7 e δ D i 0) ∧
    threeGridManyWN6 betti aux (threeGridSlotN6 e) hi = (fun i => threeGridDReadN7 e δ D i 1) := by
  intro D
  constructor
  · funext i
    apply LinearMap.ext
    intro x
    refine Eq.trans ?_ (congrFun (threeGridDInverseN7 e δ Ω₀ hΩ htan i x) 0).symm
    rw [hper i]
    simp only [threeGridManyZN6, LinearMap.comp_apply, threeShiftArgument,
      threeGridManyPullN6, LinearMap.coe_mk, AddHom.coe_mk, Equiv.apply_symm_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    change x (threeGridSlotN6 e i 0) * (betti i).Λ (1,0) +
      x (threeGridSlotN6 e i 1) * (betti i).Λ (0,1) =
      (betti i).Λ (1,0) * x (threeGridSlotN6 e i 0) +
      (betti i).Λ (0,1) * x (threeGridSlotN6 e i 1)
    ring
  · funext i
    apply LinearMap.ext
    intro x
    refine Eq.trans ?_ (congrFun (threeGridDInverseN7 e δ Ω₀ hΩ htan i x) 1).symm
    rw [hper i]
    refine (threeShiftComplex_vec aux (threeShiftPeriods (E := fun _ => E i)
      (fun _ => betti i) (fun _ => hi i)) (threeGridManyPullN6 aux (threeGridSlotN6 e) i x) 0 1).trans ?_
    have h : (fun b => (threeGridManyPullN6 aux (threeGridSlotN6 e) i x) (aux.symm (0,b))) =
        (fun b => x (threeGridDSlotN7 e i b)) := by
      funext b
      change x (threeGridSlotN6 e i (aux (aux.symm (0,b))).2) = _
      rw [Equiv.apply_symm_apply]
      rfl
    rw [h]

#print axioms threeGridZeroDirectionsN7
#print axioms threeGridZeroG2N7
end Q484.ChartPhysical
