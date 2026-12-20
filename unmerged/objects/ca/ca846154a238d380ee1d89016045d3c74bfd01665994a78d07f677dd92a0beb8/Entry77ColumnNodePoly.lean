import Q484.Katz.Entry77ColumnNode
namespace Q484.Katz
open Q484.Crystal Q484.JointCrystal Q484.Criterion MvPolynomial Matrix
noncomputable section
variable {I J K V : Type} [Fintype (Col I J)] [DecidableEq (Col I J)]
  [Field K] [CharZero K]
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000


theorem entry77NodePoly_eval [IsEmpty I] [IsEmpty J] (idx : Fin 2 × Fin 2 → V)
    (pt : V → K) (B : Matrix (Fin 2) (Fin 2) K) (hb : ∀ i j, pt (idx (i,j)) = B i j)
    (p : MvPolynomial (MarkIndex I J ⊕ (Fin 2 × Fin 2)) ℚ)
    (A : Matrix (Fin 2) (Fin 2) ℚ) (k : ℕ) :
    (fun w : Fin k → Col I J => aeval pt (entry77FullPoly idx p A w)) =
      Q484.Readout.pureCoordinates k (jetDirection I J K) -
        (aeval (markedEntries 0 B) p / aeval (markedEntries 0 (A.map (algebraMap ℚ K))) p) •
          Q484.Readout.pureCoordinates k ((jetMatrix B 0 0).adjugate *ᵥ
            (jetMatrix (A.map (algebraMap ℚ K)) 0 0 *ᵥ jetDirection I J K)) := by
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
    cases s <;> simp [jetDirection, Matrix.one_apply]
  have hp : (aeval pt).comp (aeval (Sum.elim (fun _ : MarkIndex I J => (0 : MvPolynomial V ℚ))
      (X ∘ idx))) = aeval (markedEntries 0 B) := by
    ext i
    cases i <;> simp [markedEntries,hb]
  have hq : (Algebra.ofId ℚ K).comp (aeval (markedEntries (0 : MarkIndex I J → ℚ) A)) =
      aeval (markedEntries 0 (A.map (algebraMap ℚ K))) := by
    ext i
    cases i <;> simp [markedEntries]
  funext w
  unfold entry77FullPoly
  rw [← hadj, ← ha, he, ← hp, ← hq]
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Q484.Readout.pureCoordinates,map_sub,
    map_prod,map_mul,aeval_C,map_inv₀,div_eq_mul_inv,Matrix.mulVec,dotProduct,map_sum,
    Matrix.map_apply,AlgHom.comp_apply,Algebra.ofId_apply]
  rfl

open Q484.Smooth Q484.CrystalFull
theorem entry77ColumnNodePoly [Fintype (Col Empty Empty)] [DecidableEq (Col Empty Empty)]
    {d : ℕ} (h : Fin d ≃ Letter Unit) (U Z : Frame ℂ)
    (idx : Fin 2 × Fin 2 → V) (pt : V → ℂ) (hz : ∀ i j, pt (idx (i,j)) = Z i j)
    (p : MvPolynomial (MarkIndex Empty Empty ⊕ (Fin 2 × Fin 2)) ℚ)
    (A : Matrix (Fin 2) (Fin 2) ℚ) (k : ℕ) :
    let A₀ := A.map (algebraMap ℚ ℂ)
    let ratio := aeval (markedEntries 0 Z) p / aeval (markedEntries 0 A₀) p
    let e := entry77ColumnFull h
    globalFullTransform (fun _ : Fin k => entry77ColumnNode h U Z)
      (fun w => aeval pt (entry77FullPoly idx p A (e ∘ w))) =
      Q484.Readout.pureCoordinates k (rawFrame U Z 0 ∘ e) -
        (ratio * Z.det^(2*k)) • Q484.Readout.pureCoordinates k (rawFrame U A₀ 0 ∘ e) := by
  intro A₀ ratio e
  let t := (jetMatrix Z (0 : MarkIndex Empty Empty → ℂ) 0).adjugate *ᵥ
    (jetMatrix A₀ 0 0 *ᵥ jetDirection Empty Empty ℂ)
  have trans : (entry77ColumnNode h U Z)ᵀ *ᵥ (t ∘ e) =
      Z.det^2 • (rawFrame U A₀ 0 ∘ e) := by
    unfold e
    rw [entry77ColumnNode_action]
    have v := adjugate_orbit (periodMatrix U) (jetMatrix Z (0 : MarkIndex Empty Empty → ℂ) 0)
      (jetMatrix A₀ 0 0 *ᵥ jetDirection Empty Empty ℂ)
    rw [jetDirection_image,jetMatrix_det_pow,Fintype.card_empty,zero_add] at v
    change (periodMatrix U *ᵥ (jetMatrix Z 0 0 *ᵥ t)) = _ at v
    simp only [periodMatrix,jetMatrix,LinearMap.toMatrix'_mulVec] at v
    rw [v]
    rfl
  funext g
  have he := globalFullTransform_pure (fun _ : Fin k => entry77ColumnNode h U Z)
    (fun _ => jetDirection Empty Empty ℂ ∘ e) g
  have ht := globalFullTransform_pure (fun _ : Fin k => entry77ColumnNode h U Z)
    (fun _ => t ∘ e) g
  simp only [trans,Pi.smul_apply,smul_eq_mul,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,← pow_mul] at ht
  simp only [e,entry77ColumnNode_direction] at he
  have hj (w : Fin k → Fin (d+1)) := congrFun (entry77NodePoly_eval idx pt Z hz p A k) (e ∘ w)
  change (∑ w, (∏ a, entry77ColumnNode h U Z (w a) (g a)) * aeval pt (entry77FullPoly idx p A (e ∘ w))) = _
  simp only [hj,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Q484.Readout.pureCoordinates,
    Function.comp_apply,mul_sub,Finset.sum_sub_distrib]
  unfold globalFullTransform at he ht
  simp only [Function.comp_apply,e] at he ht ⊢
  rw [← he, mul_assoc ratio, ← ht, Finset.mul_sum]
  exact congrArg (_ - ·) (Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _)
#print axioms entry77ColumnNodePoly
end
end Q484.Katz
