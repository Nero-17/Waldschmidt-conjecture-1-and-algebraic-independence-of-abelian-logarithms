import Q484.HeightFull.OrbitShiftPureLambda
import Q484.HeightFull.OrbitShiftLocalAll
namespace Q484.Height
open Q484.Crystal Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
variable {I : Type} [LinearOrder I] [Fintype I] {N d : ℕ} [NeZero N]
    (e : Fin d ≃ Col I (PairIndex I))
local notation "Rows" => (Fin d → ZMod N)
local notation "J" => (I ⊕ (Bool × Fin 2))
local notation "A" => (ZMod N × ZMod N)
variable {B E U : Type} [AddCommGroup B] [AddCommGroup E] [AddCommGroup U]
  (Q : E) (basis : killedBy N E ≃+ TorsionCoords I N)
  (β : killedBy N U ≃+ ZMod N × ZMod N) (b : killedBy N B ≃+ ZMod N × ZMod N)
  (p : E →+ (I → B)) (t : U →+ B)
open MarkedProjection
variable {K : Type} [NormedField K] [DecidableEq K]
  (W : WeierstrassCurve.Affine K) [W.IsElliptic] (emb : B →+ W.Point)
  {M : I → Type} [∀ i, Fintype (M i)] (D : ∀ i, M i → B)


theorem orbitShiftLambdaSum (z : Rows)
    (hz : z ∉ orbitShiftLocalBad e Q basis β p t W emb (orbitDeleted D)) :
    let R := orbitShiftActual e Q basis β p t z
    let f := fun x : B => Real.log (max 1 ‖affineCoords W (emb x) false‖) / 2
    Good (fun i => R (.inl i)) D ∧ (∀ s i, R (.inr (s,i)) ≠ 0) ∧
    (∑ j, f (R j)) +
      (∑ i, ∑ k, (f (R (.inl i) - D i k) + f (R (.inl i) + D i k))) ≤
      ((Fintype.card J : ℝ) + 2 * ∑ i, (Fintype.card (M i) : ℝ)) * Real.log ‖(N : K)‖⁻¹ := by
  intro R f
  have h := orbitShiftLocalLambda e Q basis β p t W emb (orbitDeleted D) z hz
  have h0 (j : J) : (0:B) ∈ orbitDeleted D j := by
    cases j <;> simp [orbitDeleted]
  refine ⟨fun i => ⟨(h _ _ (h0 (.inl i))).1, fun k => ⟨?_,?_⟩⟩,
    fun s i => (h _ _ (h0 (.inr (s,i)))).1,?_⟩
  · exact (h (.inl i) _ ((orbitDeleted_mem D i _).mpr (.inr ⟨k,.inl rfl⟩))).1
  · exact (h (.inl i) _ ((orbitDeleted_mem D i _).mpr (.inr ⟨k,.inr rfl⟩))).1
  rw [add_mul]
  apply add_le_add
  · simpa only [MarkedUnit.rowLambda,sub_zero,R,f,id_eq] using!
      orbitShiftLocalRowLambda e Q basis β p t W emb (orbitDeleted D) z hz id
        (fun _ => 0) h0
  · rw [mul_sum,sum_mul]
    refine sum_le_sum fun i _ => ?_
    have hm := (orbitShiftLocalMixed e Q basis β p t W emb D z hz i).2
    refine (sum_le_sum (s := univ) fun k _ =>
      add_le_add (hm k).1.2.2 (hm k).2.2.2).trans ?_
    simp only [sum_const,card_univ,nsmul_eq_mul]
    exact le_of_eq (by ring)
end
#print axioms orbitShiftLambdaSum
end Q484.Height


