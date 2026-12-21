import Q484.HeightFull.RankSpanLast
open scoped TensorProduct
namespace Q484.Height
open Q484.HeightFull
open scoped Classical
theorem actualFineLastDet {G T F : Type} [AddCommGroup G] {p n : ℕ} [Fact p.Prime]
    [Field T] [Field F] [Algebra F T] [Algebra ℚ_[p] T]
    (P : Fin (n+1) → G) (q : G →+ ℚ_[p]) (B : LinearMap.BilinForm ℚ_[p] (ℚ_[p] ⊗[ℤ] G))
    (linear : (ℚ_[p] ⊗[ℤ] G) →ₗ[ℚ_[p]] ℚ_[p])
    (hl : ∀ x : G, linear (1 ⊗ₜ[ℤ] x) = q x)
    (span : RankSpanStatement (F:=F) (T:=T) P q B linear) :
        let b := fun i => (1 : ℚ_[p]) ⊗ₜ[ℤ] P i
        let v := fun i : Fin n => b i.castSucc -
          (q (P i.castSucc) / q (P (Fin.last n))) • b (Fin.last n)
        let M := Matrix.of fun i j => algebraMap ℚ_[p] T (B (v i) (v j))
        let D := IntermediateField.adjoin F (Set.range fun i => algebraMap ℚ_[p] T (q (P i)))
        (Matrix.of fun i j => B (v i) (v j)).det ≠ 0 ∧
        (0 < n → q (P (Fin.last n)) ≠ 0 ∧ LinearIndependent ℚ_[p] v ∧
        Submodule.span ℚ_[p] (Set.range v) =
          Submodule.span ℚ_[p] (Set.range b) ⊓ LinearMap.ker linear ∧
        (∃ basis : Module.Basis (Fin n) ℚ_[p] ↥(Submodule.span ℚ_[p] (Set.range b) ⊓
            LinearMap.ker linear : Submodule ℚ_[p] (ℚ_[p] ⊗[ℤ] G)),
          ∀ i, (basis i).val = v i) ∧
        AlgebraicIndependent D (fun z : PairIndex (Fin n) => M z.val.1 z.val.2) ∧
        Transcendental D M.det) := by
  intro b v M D
  by_cases hn : n = 0
  · subst n
    constructor
    · simp
    · intro h
      exact (Nat.lt_irrefl _ h).elim
  letI : NeZero n := ⟨hn⟩
  have joint := rankSpanLast (F:=F) (T:=T) P q B linear hl span
  refine ⟨?_, fun _ => joint⟩
  have ht : Transcendental D M.det := joint.2.2.2.2.2
  intro hz
  apply ht
  change IsAlgebraic D M.det
  have hm : M.det = 0 := by
    change ((algebraMap ℚ_[p] T).mapMatrix (Matrix.of fun i j => B (v i) (v j))).det = 0
    rw [← RingHom.map_det,hz,map_zero]
  rw [hm]
  exact (show IsIntegral D (0 : T) from isIntegral_zero).isAlgebraic
end Q484.Height
