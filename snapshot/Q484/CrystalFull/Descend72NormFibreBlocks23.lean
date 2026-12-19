import Q484.CrystalFull.Descend72NormFibre23
import Q484.CrystalFull.Descend72NormBlocks23

namespace Q484.CrystalFull

/-- Three sections on a fibre consisting of copies of one local algebra.
The residue character and the two bases are shared by all three sections. -/
theorem descend72NormFibreBlocks23 {R B k D n I : Type*}
    [CommRing R] [CommRing B] [Field k] [CommRing D] [Algebra R B] [Algebra k D]
    [FiniteDimensional k D] [Fintype I] [Fintype n] [DecidableEq n]
    (b : Module.Basis n R B) (b' : Module.Basis n k (I → D))
    (s : R →+* k) (q : B →+* (I → D))
    (hs : ∀ r : R, q (algebraMap R B r) = algebraMap k (I → D) (s r))
    (hb : ∀ i, q (b i) = b' i)
    (φ : D →ₐ[k] k) (hn : ∀ z : D, φ z = 0 → IsNilpotent z)
    (x : Fin 3 → B) :
    let M : Fin 3 → Matrix n n R := fun a => LinearMap.toMatrix b b (Algebra.lmul R B (x a))
    ∀ a, (M a).map s = LinearMap.toMatrix b' b' (Algebra.lmul k (I → D) (q (x a))) ∧
      s (M a).det = ∏ i, φ (q (x a) i) ^ Module.finrank k D := by
  intro M a
  obtain ⟨hm, hd⟩ := descend72NormFibre23 b b' s q hs hb (x a)
  exact ⟨hm, hd.trans (descend72NormBlocks23 φ hn (q (x a)))⟩

#print axioms descend72NormFibreBlocks23
end Q484.CrystalFull
