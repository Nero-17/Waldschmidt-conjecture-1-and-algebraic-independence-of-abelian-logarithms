import Q484.CrystalFull.Descend72NormLengthN7
namespace Q484.CrystalFull
theorem descend72NormBlocks23 {k B I : Type*} [Field k] [CommRing B] [Algebra k B]
    [FiniteDimensional k B] [Fintype I] (φ : B →ₐ[k] k)
    (hn : ∀ z : B, φ z = 0 → IsNilpotent z) (x : I → B) :
    LinearMap.det (Algebra.lmul k (I → B) x) = ∏ i, φ (x i) ^ Module.finrank k B := by
  classical
  have he : Algebra.lmul k (I → B) x = LinearMap.pi (fun i : I =>
      (Algebra.lmul k B (x i)).comp (LinearMap.proj i)) := by
    apply LinearMap.ext
    intro y
    funext i
    rfl
  rw [he, LinearMap.det_pi (fun i : I => Algebra.lmul k B (x i))]
  exact Finset.prod_congr rfl fun i _ => descend72NormLengthN7 φ hn (x i)
#print axioms descend72NormBlocks23
end Q484.CrystalFull
