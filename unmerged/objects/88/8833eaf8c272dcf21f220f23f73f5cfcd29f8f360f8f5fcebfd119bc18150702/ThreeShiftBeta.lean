import Q484.MixedSlots.ThreeShiftPeriods
import Q484.MixedSlots.ThreeShiftSecond
import Q484.Crystal.TracePeriodSecant
namespace Q484.MixedSlots
open Q484.Crystal Q484.JointCrystal Q484.FourierCut Filter Topology Matrix
open scoped PeriodPair
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 5000

variable {K L G : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  [AddCommGroup G] {N : ℕ} [NeZero N] {E : Fin 3 → WeierstrassCurve.Affine K}
  (d : ∀ i, CurveBetti (E i) L) (e : Fin 6 ≃ Fin 3 × Fin 2)
  (hi : ∀ i, LinearIndependent ℝ ![(d i).Λ (1,0),(d i).Λ (0,1)])
  (param : ∀ i, threeShiftParam d hi i) (x : Fin 6 → Fin N) (i : Fin 3)

include param in
theorem threeShiftBeta
    (r : G →+ (((E i).baseChange L).baseChange ℂ).toAffine.Point)
    (inj : Function.Injective r) (T : G) (hT : threeShiftComplexPoint d e x i = r T) :
    let pp := threeShiftPair d hi i
    let W := ((E i).baseChange L).baseChange ℂ
    let c := fun j => (gridPoint x j : ℂ)
    ∃ (z : G → ℂ) (η : pp.lattice.toAddSubgroup →+ ℂ) (v : pp.lattice.toAddSubgroup),
      (∀ u ∉ pp.lattice, ∀ w ∉ pp.lattice, ℘[pp] u ≠ ℘[pp] w →
        ℘[pp] (u+w) = ((℘'[pp] u-℘'[pp] w)/(2*(℘[pp] u-℘[pp] w)))^2 - ℘[pp] u - ℘[pp] w) ∧
      (∀ u ∉ pp.lattice, ∀ v : pp.lattice.toAddSubgroup,
        tracePeriodZeta pp (u+v.val) = tracePeriodZeta pp u + η v) ∧
      (∀ P Q, z P + z Q - z (P+Q) ∈ pp.lattice) ∧
      (∀ P, P ≠ 0 → z P ∉ pp.lattice) ∧
      (∀ P, P ≠ 0 → ℘[pp] (z P) = affineCoords W.toAffine (r P) false + W.b₂/12 ∧
        ℘'[pp] (z P) = 2*affineCoords W.toAffine (r P) true + W.a₁*affineCoords W.toAffine (r P) false + W.a₃) ∧
      v.val = N • z T ∧ z T = threeShiftArgument d e i c ∧
      η v / N = threeShiftArgumentSecond e (threeShiftPeriods d hi) i c := by
  classical
  intro pp W c
  have ker (u : ℂ) : (d i).exp u = 0 ↔ u ∈ pp.lattice := by
    change _ ↔ u ∈ (pp.lattice : Set ℂ)
    rw [← threeShiftPeriods_range d hi i]
    exact (d i).exactness u
  have coord (u : ℂ) (hu : u ∉ pp.lattice) :
      ℘[pp] u = affineCoords W.toAffine ((d i).exp u) false + W.b₂/12 ∧
      ℘'[pp] u = 2*affineCoords W.toAffine ((d i).exp u) true +
        W.a₁*affineCoords W.toAffine ((d i).exp u) false + W.a₃ := by
    obtain ⟨hx,_,hy⟩ := entry75LocalCoords W (d i).exp pp (param i) u hu
    exact ⟨by rw [hx.self_of_nhds.2,sub_add_cancel],hy.symm⟩
  choose z hz hzt using show ∀ P, ∃ u, (d i).exp u = r P ∧ (P = T → u = threeShiftArgument d e i c) from by
    intro P
    by_cases h : P = T
    · subst P
      exact ⟨_,(threeShiftArgument_grid d e x i).trans hT,fun _ => rfl⟩
    obtain ⟨u,hu⟩ := (d i).hexp (r P)
    exact ⟨u,hu,fun h' => (h h').elim⟩
  have mem (P : G) (hn : P ≠ 0) : z P ∉ pp.lattice := by
    intro h
    exact hn (inj ((hz P).symm.trans (((ker _).mpr h).trans (map_zero r).symm)))
  obtain ⟨η,shift⟩ := trace_period_quasi pp _ (trace_period_zeta_deriv pp)
  let f : ℤ × ℤ →+ pp.lattice.toAddSubgroup := (d i).Λ.codRestrict _ (fun k =>
    (ker _).mp (((d i).exactness _).mpr ⟨k,rfl⟩))
  have hh := entry75HalfShift (d i).exp (d i).Λ (η.comp f) (d i).hinj (d i).exactness
    _ (trace_period_zeta_neg pp) (fun u hu k => shift u (mt (ker u).mpr hu) (f k))
  let m := (x (e.symm (i,0))).val
  let n := (x (e.symm (i,1))).val
  refine ⟨z,η,f (m,n),trace_period_secant _ pp (d i).exp ker coord,shift,?_,mem,?_,?_,hzt T rfl,?_⟩
  · intro P Q
    apply (ker _).mp
    rw [map_sub,map_add,hz,hz,hz,map_add,sub_self]
  · intro P hn
    simpa only [hz] using coord (z P) (mem P hn)
  · rw [hzt T rfl]
    change (d i).Λ (m,n) = N • (c (e.symm (i,0)) * (d i).Λ (1,0) + c (e.symm (i,1)) * (d i).Λ (0,1))
    rw [threeShiftLatticeLinear d i m n,nsmul_eq_mul]
    have hn : (N:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
    unfold m n c gridPoint
    push_cast
    field_simp
    <;> ring
  · have ha := hh (1,0) (by intro y h; have h' := congrArg Prod.fst h; change y.1+y.1=1 at h'; omega)
    have hb := hh (0,1) (by intro y h; have h' := congrArg Prod.snd h; change y.2+y.2=1 at h'; omega)
    let P := threeShiftPeriods d hi i
    change (η.comp f) (1,0) = P 1 0 at ha
    change (η.comp f) (0,1) = P 1 1 at hb
    have hs : ((m:ℤ),(n:ℤ)) = m • ((1,0) : ℤ × ℤ) + n • ((0,1) : ℤ × ℤ) := by ext <;> simp
    refine Eq.trans ?_ (threeShiftComplex_vec e (threeShiftPeriods d hi) c i 1).symm
    change (η.comp f) (m,n) / N = P.mulVec (fun k => c (e.symm (i,k))) 1
    rw [hs,map_add,map_nsmul,map_nsmul,ha,hb,nsmul_eq_mul,nsmul_eq_mul]
    simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_two,c,gridPoint,m,n]
    push_cast
    ring

#print axioms threeShiftBeta
end
end Q484.MixedSlots
