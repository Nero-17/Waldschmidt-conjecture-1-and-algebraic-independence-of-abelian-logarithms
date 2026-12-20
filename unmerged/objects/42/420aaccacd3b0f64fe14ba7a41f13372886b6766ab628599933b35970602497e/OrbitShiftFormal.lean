import Q484.Crystal.TraceSlopeBallPoint
import Q484.HeightFull.OrbitShiftBall

namespace Q484.Height
open Q484.Crystal WeierstrassCurve.Affine
noncomputable section
set_option maxHeartbeats 3000000
variable {K : Type} [NormedField K] [IsUltrametricDist K]
    [CharZero K] [DecidableEq K] (W : WeierstrassCurve.Affine K) [W.IsElliptic]
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (ha : ‖W.a₄‖ ≤ 1) (hb : ‖W.a₆‖ ≤ 1)

include h₁ h₂ h₃ ha hb in
theorem receiving_ball_add (P Q : W.Point)
    (hp : P ≠ 0) (hq : Q ≠ 0) (he : P ≠ -Q)
    (big : 1 < ‖affineCoords W P false‖) (big' : 1 < ‖affineCoords W Q false‖) :
    1 < ‖affineCoords W (P+Q) false‖ := by
  let x := fun R => affineCoords W R false
  let y := fun R => affineCoords W R true
  have eqn := trace_slope_ball_short W h₁ h₂ h₃
  obtain ⟨hy,hr,hr1,_,hw,px⟩ :=
    trace_slope_ball_coords W.a₄ W.a₆ (x P) (y P) ha hb (eqn P hp) big
  obtain ⟨hv,_,hr2,_,hw',pu⟩ :=
    trace_slope_ball_coords W.a₄ W.a₆ (x Q) (y Q) ha hb (eqn Q hq) big'
  let r := max ‖x P/y P‖ ‖x Q/y Q‖
  have pos : 0 < r := hr.trans_le (le_max_left _ _)
  have small : r < 1 := max_lt hr1 hr2
  have same : x P = x Q → y P = y Q := by
    intro h
    rcases (trace_slope_coordinate_iff W P Q hp hq).mp h with e | e
    · rw [e]
    · exact (he (by rw [e,neg_neg])).elim
  obtain ⟨ne,bound,_⟩ := trace_slope_ball_step W h₁ h₂ h₃ ha hb
    (x P) (y P) (x Q) (y Q) r pos small hy hv same (le_max_left _ _) (le_max_right _ _)
    (hw.le.trans (pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) 3))
    (hw'.le.trans (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) 3))
    (eqn P hp) (eqn Q hq) px pu
  have sy := (trace_slope_ball_sum W P Q hp hq he).2
  have nz : y (P+Q) ≠ 0 := by unfold y; rw [sy]; exact ne
  have sy' : ‖1/y (P+Q)‖ < 1 := by
    unfold y
    rw [sy]
    exact bound.trans_lt (pow_lt_one₀ pos.le small (by decide))
  rw [norm_div,norm_one,div_lt_iff₀ (norm_pos_iff.mpr nz),one_mul] at sy'
  have hn : P+Q ≠ 0 := fun e => he (eq_neg_of_add_eq_zero_left e)
  by_contra! hs
  have hl : ‖y (P+Q)‖^2 ≤ 1 := by
    rw [← norm_pow,show y (P+Q)^2 = _ from eqn _ hn]
    apply (IsUltrametricDist.norm_add_le_max _ _).trans
    refine max_le ?_ hb
    apply (IsUltrametricDist.norm_add_le_max _ _).trans
    rw [norm_pow,norm_mul]
    exact max_le (pow_le_one₀ (norm_nonneg _) hs)
      (mul_le_one₀ ha (norm_nonneg _) hs)
  exact (one_lt_pow₀ sy' (by decide : (2 : ℕ) ≠ 0)).not_ge hl

def receivingFormalSubgroup : AddSubgroup W.Point where
  carrier := {P | P = 0 ∨ 1 < ‖affineCoords W P false‖}
  zero_mem' := Or.inl rfl
  neg_mem' := by
    rintro P (rfl | h)
    · exact Or.inl neg_zero
    · right
      cases P <;> exact h
  add_mem' := by
    intro P Q h k
    by_cases hp : P = 0
    · rwa [hp,zero_add]
    by_cases hq : Q = 0
    · rwa [hq,add_zero]
    by_cases he : P = -Q
    · exact Or.inl (by rw [he,neg_add_cancel])
    exact Or.inr (receiving_ball_add W h₁ h₂ h₃ ha hb P Q hp hq he
      (Or.resolve_left h hp) (Or.resolve_left k hq))

theorem receivingFormalSubgroup_torsion (N : ℕ) (unit : ‖(N : K)‖ = 1) :
    ∀ z ∈ receivingFormalSubgroup W h₁ h₂ h₃ ha hb, N • z = 0 → z = 0 := by
  intro z hz ht
  by_contra hn
  have big : 1 < ‖affineCoords W z false‖ := Or.resolve_left hz hn
  have bound := trace_slope_ball_point W h₁ h₂ h₃ ha hb z hn N ht
    (norm_pos_iff.mp (by rw [unit]; exact zero_lt_one)) unit.le
  rw [unit,one_pow,div_one] at bound
  exact big.not_ge bound

variable {B I E U : Type} [AddCommGroup B] [LinearOrder I] [Fintype I]
    [AddCommGroup E] [AddCommGroup U] {N d : ℕ} [NeZero N]
    (e : Fin d ≃ Col I (PairIndex I)) (Q : E) (basis : killedBy N E ≃+ TorsionCoords I N)
    (β : killedBy N U ≃+ ZMod N × ZMod N) (p : E →+ (I → B)) (t : U →+ B)
local notation "Rows" => (Fin d → ZMod N)
local notation "J" => (I ⊕ (Bool × Fin 2))

include h₁ h₂ h₃ ha hb in
theorem orbitShiftReceivingCover (emb : B →+ W.Point) (inj : Function.Injective emb)
    (unit : ‖(N : K)‖ = 1) (x : Rows) (bad : Finset Rows)
    (cover : ∀ z ∈ bad, ∃ j, let P := emb (orbitShiftActual e Q basis β p t z j); P = 0 ∨ 1 < ‖affineCoords W P false‖) :
    ∃ poles : J → Finset B, (∑ j, (poles j).card) ≤ Fintype.card J ∧
      ∀ y : Rows, y (e.symm .scalar) = 0 → (∀ j, y (e.symm (.center j)) = 0) →
        x+y ∈ bad → ∃ j, orbitShiftActual e Q basis β p t (x+y) j ∈ poles j := by
  classical
  let H := (receivingFormalSubgroup W h₁ h₂ h₃ ha hb).comap emb
  have noT : ∀ z ∈ H, N • z = 0 → z = 0 := by
    intro z hz he
    apply inj
    rw [map_zero]
    exact receivingFormalSubgroup_torsion W h₁ h₂ h₃ ha hb N unit (emb z) hz
      (by rw [← map_nsmul,he,map_zero])
  refine orbitShiftFormalCover e Q basis β p t x H noT (fun _ => {0}) ?_ bad ?_
  · intro j c hc
    rw [Finset.mem_singleton.mp hc]
    exact H.zero_mem
  · intro z hz
    obtain ⟨j,hj⟩ := cover z hz
    refine ⟨j,0,Finset.mem_singleton_self _,?_⟩
    rw [sub_zero]
    exact hj

end
end Q484.Height
