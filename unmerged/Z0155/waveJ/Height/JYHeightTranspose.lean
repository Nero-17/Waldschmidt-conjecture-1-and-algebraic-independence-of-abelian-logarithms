import JLHeightRing

namespace Q484.Height.SegreChart
open MvPolynomial AlgebraicGeometry CategoryTheory

variable {I J : Type} (K : Type) [Field K] (a : I) (b : J)
  [DecidableEq I] [DecidableEq J]

def transposeIndex (ij : {ij : I × J // ij ≠ (a,b)}) :
    {ji : J × I // ji ≠ (b,a)} :=
  ⟨ij.val.swap, fun h => ij.property (congrArg Prod.swap h)⟩

noncomputable def transposeSource :
    MvPolynomial {ij : I × J // ij ≠ (a,b)} K →ₐ[K]
      MvPolynomial {ji : J × I // ji ≠ (b,a)} K :=
  rename (transposeIndex a b)

noncomputable def transposeTarget :
    MvPolynomial ({i : I // i ≠ a} ⊕ {j : J // j ≠ b}) K →ₐ[K]
      MvPolynomial ({j : J // j ≠ b} ⊕ {i : I // i ≠ a}) K :=
  rename Sum.swap

theorem chartMap_transpose :
    (transposeTarget K a b).comp (chartMap K a b) =
      (chartMap K b a).comp (transposeSource K a b) := by
  ext ij
  by_cases hi : ij.val.1 = a <;> by_cases hj : ij.val.2 = b <;>
    simp [transposeSource, transposeTarget, transposeIndex, chartMap, hi, hj, mul_comm]

theorem transposeSource_twice :
    (transposeSource K b a).comp (transposeSource K a b) = AlgHom.id K _ := by
  ext ij
  simp [transposeSource, transposeIndex]

theorem transposeTarget_twice :
    (transposeTarget K b a).comp (transposeTarget K a b) = AlgHom.id K _ := by
  ext v
  cases v <;> simp [transposeTarget]

theorem transposeSource_kernel (p : MvPolynomial {ij : I × J // ij ≠ (a,b)} K) :
    transposeSource K a b p ∈ RingHom.ker (chartMap K b a).toRingHom ↔
      p ∈ RingHom.ker (chartMap K a b).toRingHom := by
  change chartMap K b a (transposeSource K a b p) = 0 ↔ chartMap K a b p = 0
  have h : transposeTarget K a b (chartMap K a b p) =
      chartMap K b a (transposeSource K a b p) :=
    DFunLike.congr_fun (chartMap_transpose K a b) p
  rw [← h]
  constructor
  · intro hp
    have e : transposeTarget K b a (transposeTarget K a b (chartMap K a b p)) =
        chartMap K a b p := DFunLike.congr_fun (transposeTarget_twice K a b) _
    rw [hp, map_zero] at e
    exact e.symm
  · intro hp
    rw [hp, map_zero]

theorem chartMap_transpose_spec :
    Spec.map (CommRingCat.ofHom (transposeTarget K a b).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (chartMap K a b).toRingHom) =
      Spec.map (CommRingCat.ofHom (chartMap K b a).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (transposeSource K a b).toRingHom) := by
  rw [← Spec.map_comp, ← Spec.map_comp]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom f)))
    (chartMap_transpose K a b)

#print axioms chartMap_transpose_spec
#print axioms transposeSource_kernel
#print axioms transposeSource_twice
end Q484.Height.SegreChart
