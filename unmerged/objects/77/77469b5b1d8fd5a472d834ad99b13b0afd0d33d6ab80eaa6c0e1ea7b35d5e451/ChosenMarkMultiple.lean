import Q484.HeightFull.ChosenStage
namespace Q484.Height
open Q484.Crystal Q484.HeightGrid Matrix
noncomputable section
variable {I J K : Type} [Field K] (row col : J → I)

def markedBlockMultiple (n : K) (v : Col I J → K) : Col I J → K
  | .log i a => n * v (.log i a)
  | .center j => n * v (.center j)
  | c => v c

theorem markedBlockMultiple_cancel (n : K) (hn : n ≠ 0) (v : Col I J → K) :
    markedBlockMultiple n⁻¹ (markedBlockMultiple n v) = v := by
  funext c
  cases c <;> simp [markedBlockMultiple,hn]

theorem markedBlockMultiple_shear [Fintype J] [DecidableEq J] (n : K)
    (x : MarkParam I J → K) (v : Col I J → K) :
    markedBlockMultiple n (shearLinear row col x v) =
      fun c => cross row col x Finset.univ (markedBlockMultiple n v) c +
        n * shift x c * v .scalar := by
  funext c
  cases c <;> simp [markedBlockMultiple,shearLinear,cross,shift] <;> ring

theorem markNormalized_multiple (n e : K) (hn : n ≠ 0) (U : Matrix (Fin 2) (Fin 2) K)
    (v u : I → K × K) (z c : J → K) :
    markNormalized row col e n U (n • v) (n • z) u (n • c) =
      markNormalized row col e 1 U v z u c := by
  funext a
  cases a with
  | log i a =>
    fin_cases a <;> simp [markNormalized,markShift] <;> field_simp <;> ring
  | center j =>
    simp [markNormalized,markCentral,markDet]
    field_simp
  | _ => rfl

theorem twistStopped_multiple (n : ℂ) (hn : n ≠ 0)
    (Ω : Matrix (Fin 2) (Fin 2) ℂ) (B : I → Fin 2 → ℂ) (γ : J → ℂ) :
    markNormalized row col 1 n Ω.adjugate
      (fun i => (twistV Ω (n • B) i 0,twistV Ω (n • B) i 1)) (-(n • γ)) 0 0 =
      twistStoppedVector row col 1 Ω B γ 0 := by
  have eq : (fun i => (twistV Ω (n • B) i 0,twistV Ω (n • B) i 1)) =
      n • (fun i => (twistV Ω B i 0,twistV Ω B i 1)) := by
    funext i
    simp [twistV,mulVec_smul]
    constructor <;> ring
  rw [eq,← smul_neg]
  simpa only [smul_zero,twistStoppedVector,add_zero] using
    markNormalized_multiple row col n 1 hn Ω.adjugate
      (fun i => (twistV Ω B i 0,twistV Ω B i 1)) 0 (-γ) 0

theorem markMatrix_multiple [Fintype (Col I J)] [DecidableEq (Col I J)]
    (n e : ℂ) (hn : n ≠ 0) (u : I → ℂ × ℂ) (c : J → ℂ) :
    markMatrix row col e n u (n • c) = markMatrix row col e 1 u c := by
  unfold markMatrix
  congr 1
  apply LinearMap.ext
  intro w
  funext j
  change markAct row col e n u (n • c) w j = markAct row col e 1 u c w j
  cases j <;> simp [markAct] <;> field_simp <;> ring

#print axioms markMatrix_multiple
#print axioms markedBlockMultiple_shear
#print axioms markNormalized_multiple
#print axioms twistStopped_multiple
end
end Q484.Height
