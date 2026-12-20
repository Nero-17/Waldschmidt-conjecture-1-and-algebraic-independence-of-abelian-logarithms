import Q484.Katz.Entry77CutPoly
namespace Q484.Katz
open Q484.Crystal Q484.JointCrystal Q484.Criterion MvPolynomial Matrix
noncomputable section
variable {I J K V : Type} [Fintype (Col I J)] [DecidableEq (Col I J)]
  [Field K] [CharZero K]
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

def entry77JetPoly (I J : Type) [Fintype (Col I J)] [DecidableEq (Col I J)]
    (idx : Fin 2 × Fin 2 → V) : Matrix (Col I J) (Col I J) (MvPolynomial V ℚ) :=
  Matrix.of fun s t => match s with
    | .moving i j => ∑ a, X (idx (i,a)) * C ((Pi.single t 1 : Col I J → ℚ) (.moving a j))
    | _ => C ((Pi.single t 1 : Col I J → ℚ) s)

theorem entry77JetPoly_eval [IsEmpty I] [IsEmpty J] (idx : Fin 2 × Fin 2 → V)
    (pt : V → K) (B : Matrix (Fin 2) (Fin 2) K) (hb : ∀ i j, pt (idx (i,j)) = B i j) :
    (entry77JetPoly I J idx).map (aeval pt) = jetMatrix B (0 : MarkIndex I J → K) 0 := by
  ext s t
  cases s with
  | log i => exact isEmptyElim i
  | center j => exact isEmptyElim j
  | _ => simp [entry77JetPoly, jetMatrix, LinearMap.toMatrix'_apply, jetMap,
      Matrix.mulVec, dotProduct, hb, Pi.single_apply] <;> split_ifs <;> simp [hb]

def entry77FullPoly (idx : Fin 2 × Fin 2 → V)
    (p : MvPolynomial (MarkIndex I J ⊕ (Fin 2 × Fin 2)) ℚ)
    (A : Matrix (Fin 2) (Fin 2) ℚ) {k : ℕ} (w : Fin k → Col I J) : MvPolynomial V ℚ :=
  (∏ i, C (jetDirection I J ℚ (w i))) -
    (aeval (Sum.elim (fun _ => (0 : MvPolynomial V ℚ)) (X ∘ idx)) p *
      C ((aeval (markedEntries 0 A) p)⁻¹)) *
    ∏ i, ((entry77JetPoly I J idx).adjugate *ᵥ
      (fun j => C ((jetMatrix A 0 0 *ᵥ jetDirection I J ℚ) j))) (w i)

theorem entry77FullPoly_eval [IsEmpty I] [IsEmpty J] (idx : Fin 2 × Fin 2 → V)
    (pt : V → K) (B : Matrix (Fin 2) (Fin 2) K) (hb : ∀ i j, pt (idx (i,j)) = B i j)
    (det : B.det = 1) (p : MvPolynomial (MarkIndex I J ⊕ (Fin 2 × Fin 2)) ℚ)
    (A : Matrix (Fin 2) (Fin 2) ℚ) (k : ℕ) :
    (fun w : Fin k → Col I J => aeval pt (entry77FullPoly idx p A w)) =
      polyH k (Q484.Readout.pureCoordinates k) (jetMatrix B 0 0)
        (jetMatrix (A.map (algebraMap ℚ K)) 0 0) (jetDirection I J K)
        (aeval (markedEntries 0 B) p) (aeval (markedEntries 0 (A.map (algebraMap ℚ K))) p) := by
  have hadj := ((aeval pt : MvPolynomial V ℚ →ₐ[ℚ] K).map_adjugate
    (entry77JetPoly I J idx)).trans (congrArg Matrix.adjugate (entry77JetPoly_eval idx pt B hb))
  have ha : (jetMatrix A (0 : MarkIndex I J → ℚ) 0).map (algebraMap ℚ K) =
      jetMatrix (A.map (algebraMap ℚ K)) 0 0 := by
    ext s t
    cases s with
    | log i => exact isEmptyElim i
    | center j => exact isEmptyElim j
    | _ => simp [jetMatrix, LinearMap.toMatrix'_apply, jetMap, Matrix.mulVec, dotProduct,
        Pi.single_apply] <;> split_ifs <;> simp
  have he : jetDirection I J K = fun j => algebraMap ℚ K (jetDirection I J ℚ j) := by
    funext s
    cases s <;> simp [jetDirection, Matrix.one_apply] <;> split_ifs <;> simp
  have hp : (aeval pt).comp (aeval (Sum.elim (fun _ : MarkIndex I J => (0 : MvPolynomial V ℚ))
      (X ∘ idx))) = aeval (markedEntries 0 B) := by
    ext i
    cases i <;> simp [markedEntries,hb]
  have hq : (Algebra.ofId ℚ K).comp (aeval (markedEntries (0 : MarkIndex I J → ℚ) A)) =
      aeval (markedEntries 0 (A.map (algebraMap ℚ K))) := by
    ext i
    cases i <;> simp [markedEntries]
  funext w
  unfold entry77FullPoly polyH
  rw [jetMatrix_det _ _ _ det, one_pow, one_smul, ← hadj, ← ha, he, ← hp, ← hq]
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Q484.Readout.pureCoordinates,map_sub,
    map_prod,map_mul,aeval_C,map_inv₀,div_eq_mul_inv,Matrix.mulVec,dotProduct,map_sum,
    Matrix.map_apply,AlgHom.comp_apply,Algebra.ofId_apply]
  first | rfl | simp only [map_sum, map_mul, map_inv₀, Algebra.ofId_apply] <;> rfl
#print axioms entry77FullPoly_eval
end
end Q484.Katz
