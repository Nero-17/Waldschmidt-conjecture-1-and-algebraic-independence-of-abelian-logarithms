import CommonRegulatorsFromJoint

namespace Q484.Signed
open IntermediateField

set_option maxHeartbeats 1000000 in
theorem commonRegulatorsOfPolarization {K L ι G : Type*}
    [Field K] [Field L] [Algebra K L] [AddCommGroup G]
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (P : ι → G) (logarithm : G →+ L) (pairing : G →+ G →+ L)
    (t : ι → L) (g : Sym2 ι → L) (i j : Sym2 ι → ι)
    (rep : ∀ z, s(i z, j z) = z)
    (symm : ∀ X Y, pairing X Y = pairing Y X)
    (n : ℕ) (c : K) (hn : (n : K) ≠ 0)
    (marked : ∀ z, pairing (n • P (i z)) (n • P (j z)) =
      g z - t (i z) * logarithm (n • P (j z)) -
        algebraMap K L c * logarithm (n • P (i z)) * logarithm (n • P (j z)))
    {A B u x y : L} (hu : u ≠ 0) (hxy : x ≠ y)
    (huK : u ∈ (⊥ : IntermediateField K L)) (hx : x ∈ (⊥ : IntermediateField K L))
    (hy : y ∈ (⊥ : IntermediateField K L))
    (joint : AlgebraicIndependent K (Sum.elim
      (Sum.elim (Sum.elim (fun k => logarithm (n • P k)) t) g)
      (fun r : Bool => if r then B else A))) :
    let M := Matrix.of fun k l => pairing (P k) (P l)
    let q := fun k => logarithm (P k)
    let b := dotProduct q (M.adjugate.mulVec q)
    let F := commonMarkField K (fun k => logarithm (n • P k)) t g
    b ≠ 0 ∧ adjoin F {regulatorValue M.det b u A B x, regulatorValue M.det b u A B y} =
      adjoin F {A, B} ∧ AlgebraicIndependent F (fun r : Bool =>
        if r then regulatorValue M.det b u A B y else regulatorValue M.det b u A B x) := by
  let h : Sym2 ι → L := fun z => pairing (P (i z)) (P (j z))
  have logs : (fun k => logarithm (n • P k)) =
      (fun k => algebraMap K L (n : K) * logarithm (P k)) := by
    funext k
    simp only [map_nsmul, nsmul_eq_mul, map_natCast]
  have formula : ∀ z, algebraMap K L ((n : K)^2) * h z =
      g z - t (i z) * (algebraMap K L (n : K) * logarithm (P (j z))) -
      algebraMap K L c * (algebraMap K L (n : K) * logarithm (P (i z))) *
        (algebraMap K L (n : K) * logarithm (P (j z))) := by
    intro z
    have hz := marked z
    have scale (X Y : G) : pairing (n • X) Y = (n : L) * pairing X Y := by
      rw [symm (n • X) Y, map_nsmul, nsmul_eq_mul, symm Y X]
    rw [scale, map_nsmul, map_nsmul, map_nsmul] at hz
    simp only [nsmul_eq_mul] at hz
    simp only [map_mul, map_natCast, h, pow_two, mul_assoc]
    simpa only [mul_assoc] using hz
  have matrix_eq : (Matrix.of fun k l => pairing (P k) (P l)) =
      (Matrix.of fun k l => h s(k,l)) := by
    ext k l
    change pairing (P k) (P l) = pairing (P (i s(k,l))) (P (j s(k,l)))
    rcases Sym2.eq_iff.mp (rep s(k,l)) with ⟨e,f⟩ | ⟨e,f⟩
    · rw [e, f]
    · rw [e, f, symm]
  rw [logs] at joint
  rw [matrix_eq, logs]
  exact commonRegulatorsFromJoint (fun k => logarithm (P k)) t g h i j
    (n : K) c hn formula hu hxy huK hx hy joint

end Q484.Signed
