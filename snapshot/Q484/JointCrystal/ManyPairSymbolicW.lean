import Q484.SingleCrystal.StreamDirectionFrameModel
import Q484.HeightComplex.FrameManyDerivation
namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Height.MarkedProjection MvPolynomial
noncomputable section
set_option maxHeartbeats 2400000
variable {ι V K : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
  (h : Fin d ≃ Letter ι) (lift : ι × Fin 5 → V)
  [Field K] [CharZero K] (F : Type) [Field F] [Algebra K F]
  (g₂ : Option ι × Fin 2 → K)

def manyPairSymbolicW (l : Fin d) :
    Unit × P (fun _ : Option ι × Fin 2 => Empty) →
    MvPolynomial (Unit × P (fun _ : Option ι × Fin 2 => Empty)) (MvPolynomial V F)
  | (_,none) => 0
  | (_,some (.inl _)) => 0
  | (_,some (.inr (.inl (i,r)))) =>
    let z := MvPolynomial.map (algebraMap K F) (streamDirectionSymbol h lift K (h.symm (i.1,0,i.2)) l)
    let t := MvPolynomial.map (algebraMap K F) (streamDirectionSymbol h lift K (h.symm (i.1,1,i.2)) l)
    let labels := fun _ : Option ι × Fin 2 => Empty
    ![C t + X (w labels i) * C z,
      X (w' labels i) * C z,
      (C 6 * X (w labels i)^2 - C (C (algebraMap K F (g₂ i / 2)))) * C z] r
  | (_,some (.inr (.inr (⟨_,j⟩,_)))) => Empty.elim j

theorem manyPairSymbolicW_eval (x : V → K) (Y : Option ι × Fin 2 → Empty → K)
    (l : Fin d) (j : Unit × P (fun _ : Option ι × Fin 2 => Empty)) :
    MvPolynomial.map (eval (fun i => algebraMap K F (x i))) (manyPairSymbolicW h lift F g₂ l j) =
      MvPolynomial.map (algebraMap K F) (frameManyW g₂ Y (streamDirectionEvalFrame h lift x l) j) := by
  have he (p : MvPolynomial V K) :
      eval (fun i => algebraMap K F (x i)) (MvPolynomial.map (algebraMap K F) p) =
      algebraMap K F (eval x p) := by
    have e : (eval (fun i => algebraMap K F (x i))).comp (MvPolynomial.map (algebraMap K F)) =
        (algebraMap K F).comp (eval x) := by ext <;> simp
    exact DFunLike.congr_fun e p
  rcases j with ⟨_,_|(_|⟨i,r⟩|⟨⟨i,j⟩,r⟩)⟩
  · simp [frameManyW,manyPairSymbolicW]
  · simp [frameManyW,manyPairSymbolicW,streamDirectionEvalFrame]
  · fin_cases r <;> simp [frameManyW,manyPairSymbolicW,streamDirectionEvalFrame,he,map_ofNat]
  · exact Empty.elim j

#print axioms manyPairSymbolicW_eval
end
end Q484.JointCrystal
