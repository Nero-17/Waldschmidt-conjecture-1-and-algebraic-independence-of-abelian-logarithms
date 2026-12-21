import Q484.Crystal.ExceptionNeroEvenQuaternion
import Q484.Crystal.ExceptionPairCommonN6
import Q484.Crystal.ExceptionEigenSpecialN6
import Q484.Crystal.ExceptionTwoNormalizeN6
import Q484.Crystal.ExceptionNormTestN6

namespace Q484.Crystal.NeroFirstCopy
open Q484.CrystalFull Q484.JointCrystal MvPolynomial
open scoped Classical
set_option maxHeartbeats 1600000

theorem firstManyLower (k : Type) [Field k] [CharZero k] {K α D : Type}
    [Field K] [CharZero K] [Algebra k K] [IsAlgClosed K] [Ring D] [Algebra ℚ D]
    (N : α → D → Frame K) (t : Finset α) (e : Fin t.card ≃ ↥t)
    (A : D →ₐ[ℚ] Frame K) (ζ j : D) (z : k) (B : α → Frame K)
    (hζ : ζ ^ 2 + ζ + 1 = 0) (hj : j * ζ = ζ ^ 2 * j) (hs : j ^ 2 = -1)
    (hz : (algebraMap k K z) ^ 2 = -3)
    (det : ∀ i, (B i).det = 1) (inter : ∀ i x, B i * N i x = A x * B i)
    (read :
      let d := 2 * ζ + 1
      ∀ (C : Frame K) (A' : D →ₐ[ℚ] Frame K), C.det = 1 →
      (∀ x, A' x * C = C * A x) → A' d = !![algebraMap k K z,0;0,-algebraMap k K z] →
      ∀ a : K, a ≠ 0 → A' j = !![0,a^2;-(a^2)⁻¹,0] →
      let X := fun i => !![a⁻¹,0;0,a] * (C * B (e i))
      ∀ hd : ∀ i, (X i).det = 1,
        AlgebraicIndependent k (neroEvenCoordsN6 (fun i => (⟨X i,hd i⟩ : NeroSL K)))) :
    ((3*t.card : ℕ) : Cardinal) ≤ Algebra.trdeg k (periodField k (endoEntries N) t) := by
  have ne : algebraMap k K z ≠ -algebraMap k K z := by
    intro he
    have hz0 : algebraMap k K z = 0 := by linear_combination he / 2
    rw [hz0] at hz
    norm_num at hz
  obtain ⟨A',B',jsq,anti,diag,det',inter',C,hC,move,eq⟩ :=
    exceptionEigenSpecialN6 A N B det inter ζ j hζ hj hs _ hz
  obtain ⟨a,ha,swap,_⟩ := exceptionTwoReferenceN6 A' (2*ζ+1) j jsq anti _ ne diag
  let X := fun i => !![a⁻¹,0;0,a] * (C * B (e i))
  have h (i : Fin t.card) := exceptionTwoNormalizeN6 (B' (e i)) (N (e i) (2*ζ+1))
    (N (e i) j) a (a^2) (algebraMap k K z) (-algebraMap k K z) (det' _) ha rfl
    (by rw [inter',diag]) (by rw [inter',swap])
  simp only [eq] at h
  have hd : ∀ i, (X i).det = 1 := fun i => (h i).1
  have ind : AlgebraicIndependent k (neroEvenEntry X) := read C A' hC move diag a ha swap hd
  let F := periodField k (endoEntries N) t
  have mem (i : Fin t.card) (d : D) (r s : Fin 2) : N (e i) d r s ∈ F :=
    IntermediateField.subset_adjoin k _
      (Set.mem_iUnion.mpr ⟨(e i).val, Set.mem_iUnion.mpr ⟨(e i).property, ⟨(d,r,s),rfl⟩⟩⟩)
  have hzF := IntermediateField.algebraMap_mem F z
  by_contra! low
  obtain ⟨p,hp,Y,_,hy⟩ := exceptionNeroEvenQuaternion k X F low hd _ _ hzF (F.neg_mem hzF)
    ne (fun i => N (e i) (2*ζ+1)) (fun i => N (e i) j)
    (fun i => (h i).2.1) (fun i => (h i).2.2) (fun i => mem i _) (fun i => mem i _)
  exact hy ((algebraicIndependent_iff.mp ind p hp) ▸ map_zero _)

#print axioms firstManyLower
end Q484.Crystal.NeroFirstCopy
