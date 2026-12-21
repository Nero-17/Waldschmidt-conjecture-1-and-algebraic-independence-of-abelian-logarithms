import Mathlib

namespace Q484.CrystalFull

/-- Specialisation in compatible bases works also for a nonreduced fibre. -/
theorem descend72NormFibre23 {R B k B' n : Type*} [CommRing R] [CommRing B]
    [Field k] [CommRing B'] [Algebra R B] [Algebra k B']
    [Fintype n] [DecidableEq n] (b : Module.Basis n R B) (b' : Module.Basis n k B')
    (s : R →+* k) (q : B →+* B')
    (hs : ∀ r : R, q (algebraMap R B r) = algebraMap k B' (s r))
    (hb : ∀ i, q (b i) = b' i) (x : B) :
    let M := LinearMap.toMatrix b b (Algebra.lmul R B x)
    M.map s = LinearMap.toMatrix b' b' (Algebra.lmul k B' (q x)) ∧
      s M.det = LinearMap.det (Algebra.lmul k B' (q x)) := by
  intro M
  have coords (z : B) (i : n) : s (b.repr z i) = b'.repr (q z) i := by
    have e : ∑ j, s (b.repr z j) • b' j = q z := by
      simpa only [map_sum, Algebra.smul_def, map_mul, hs, hb] using
        congrArg q (b.sum_repr z)
    simpa [Finsupp.single_apply] using congrArg (fun w => b'.repr w i) e
  have hm : M.map s = LinearMap.toMatrix b' b' (Algebra.lmul k B' (q x)) := by
    ext i j
    change s (LinearMap.toMatrix b b (Algebra.lmul R B x) i j) = _
    rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
    change s (b.repr (x * b j) i) = b'.repr (q x * b' j) i
    rw [coords, map_mul, hb]
  refine ⟨hm, ?_⟩
  have hd : s M.det = (M.map s).det := s.map_det M
  rw [hd, hm, LinearMap.det_toMatrix]

#print axioms descend72NormFibre23
end Q484.CrystalFull
