import Q484.JointCrystal.Entry75JinDirection
import Q484.Katz.Entry77ColumnNodePoly
namespace Q484.Katz
open Q484.Crystal Q484.JointCrystal Q484.Criterion MvPolynomial Matrix
noncomputable section
variable {I J K V : Type} [Fintype (Col I J)] [DecidableEq (Col I J)]
  [Field K] [CharZero K]
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def entry75PhysicalJet (m : MarkIndex I J → MvPolynomial V ℚ)
    (B : Matrix (Fin 2) (Fin 2) (MvPolynomial V ℚ))
    (Z : J → Col I J → MvPolynomial V ℚ) :
    Matrix (Col I J) (Col I J) (MvPolynomial V ℚ) :=
  Matrix.of fun s t =>
    let v : Col I J → ℚ := Pi.single t 1
    match s with
    | .log i a => ∑ b, B a b * (C (v (.log i b)) + C (v .scalar) * m (.inl (i,b)))
    | .center j => C (v (.center j)) + Z j t + C (v .scalar) * m (.inr j)
    | .moving i j => ∑ a, B i a * C (v (.moving a j))
    | _ => C (v s)

variable (p : MvPolynomial (MarkIndex I J ⊕ (Fin 2 × Fin 2)) ℚ)
    (m : MarkIndex I J → MvPolynomial V ℚ)
    (B : Matrix (Fin 2) (Fin 2) (MvPolynomial V ℚ))
    (Z : J → Col I J → MvPolynomial V ℚ)
    (n : MarkIndex I J → ℚ) (H : Matrix (Fin 2) (Fin 2) ℚ)
    (pt : V → K) (c c₀ : Cross I J K)

theorem entry75PhysicalJet_eval
    (hz : ∀ j t, aeval pt (Z j t) = c (logPart (Pi.single t 1)) j) :
    (entry75PhysicalJet m B Z).map (aeval pt) =
      jetMatrix (B.map (aeval pt)) (aeval pt ∘ m) c := by
  have h (t s : Col I J) : aeval pt (C ((Pi.single t 1 : Col I J → ℚ) s)) =
      (Pi.single t 1 : Col I J → K) s := by
    simp [Pi.single_apply]
  ext s t
  cases s <;> simp only [entry75PhysicalJet, Matrix.map_apply, Matrix.of_apply,
    jetMatrix, LinearMap.toMatrix'_apply, jetMap, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.mulVec, dotProduct, map_sum, map_add, map_mul, h, hz, Function.comp_apply]

theorem entry75PhysicalTarget (n : MarkIndex I J → ℚ) (H : Matrix (Fin 2) (Fin 2) ℚ)
    (c₀ : Cross I J K) :
    (fun s => algebraMap ℚ K ((jetMatrix H n 0 *ᵥ jetDirection I J ℚ) s)) =
      jetMatrix (H.map (algebraMap ℚ K)) (algebraMap ℚ K ∘ n) c₀ *ᵥ jetDirection I J K := by
  have h : logPart (jetDirection I J K) = 0 := rfl
  unfold jetMatrix
  rw [LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec]
  funext s
  cases s <;> simp [jetMap,h,jetDirection,Matrix.mulVec,dotProduct,
    Matrix.one_apply,Fin.sum_univ_two] <;> split_ifs <;> simp_all only [map_zero,map_one]

def entry75PhysicalSlot (s : Option (Col I J)) : MvPolynomial V ℚ :=
  s.elim (aeval (markedEntries m B) p * C ((aeval (markedEntries n H) p)⁻¹))
    ((entry75PhysicalJet m B Z).adjugate *ᵥ
      (fun j => C ((jetMatrix H n 0 *ᵥ jetDirection I J ℚ) j)))

theorem entry75PhysicalSlot_eval
    (hz : ∀ j t, aeval pt (Z j t) = c (logPart (Pi.single t 1)) j)
    (s : Option (Col I J)) :
    aeval pt (entry75PhysicalSlot p m B Z n H s) =
      s.elim (aeval (markedEntries (aeval pt ∘ m) (B.map (aeval pt))) p /
        aeval (markedEntries (algebraMap ℚ K ∘ n) (H.map (algebraMap ℚ K))) p)
        ((jetMatrix (B.map (aeval pt)) (aeval pt ∘ m) c).adjugate *ᵥ
          (jetMatrix (H.map (algebraMap ℚ K)) (algebraMap ℚ K ∘ n) c₀ *ᵥ jetDirection I J K)) := by
  cases s with
  | none =>
    have hp : (aeval pt).comp (aeval (markedEntries m B)) =
        aeval (markedEntries (aeval pt ∘ m) (B.map (aeval pt))) := by
      ext i
      cases i <;> simp [markedEntries]
    have hq : (Algebra.ofId ℚ K).comp (aeval (markedEntries n H)) =
        aeval (markedEntries (algebraMap ℚ K ∘ n) (H.map (algebraMap ℚ K))) := by
      ext i
      cases i <;> simp [markedEntries]
    rw [← hp,← hq]
    simp only [entry75PhysicalSlot,Option.elim_none,map_mul,aeval_C,map_inv₀,div_eq_mul_inv,
      AlgHom.comp_apply,Algebra.ofId_apply]
  | some s =>
    have hadj := ((aeval pt : MvPolynomial V ℚ →ₐ[ℚ] K).map_adjugate
      (entry75PhysicalJet m B Z)).trans (congrArg Matrix.adjugate (entry75PhysicalJet_eval m B Z pt c hz))
    rw [← hadj,← entry75PhysicalTarget n H c₀]
    simp only [entry75PhysicalSlot,Option.elim_some,Matrix.mulVec,dotProduct,map_sum,map_mul,
      aeval_C,Matrix.map_apply]
#print axioms entry75PhysicalSlot_eval
end
end Q484.Katz

