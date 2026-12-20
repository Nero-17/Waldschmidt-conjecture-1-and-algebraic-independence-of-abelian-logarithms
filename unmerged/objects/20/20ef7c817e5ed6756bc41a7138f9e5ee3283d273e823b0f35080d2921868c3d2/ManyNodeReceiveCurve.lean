import Q484.JointCrystal.ManyNodeReceiveDisk
import Q484.HeightFull.MarkedPhysicalCurveReceive
import Q484.HeightFull.HpSlopeWindow
import Q484.JointCrystal.CurveBoxChartPoints
namespace Q484.JointCrystal
open Q484.Height.SigmaPeriods Q484.Height Q484.HeightFull Q484.HeightDisk Q484.Crystal WeierstrassCurve.Affine Finset
open scoped Classical
set_option maxHeartbeats 2200000
variable {L F V B Cp : Type} [Field L] [Field F] [CharZero F] [Algebra L F]
    [instF : DecidableEq F] [AddCommGroup B] [NontriviallyNormedField Cp] [CharZero Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp]
open Q484.Height.MarkedProjection Q484.Height.MarkedUnit
theorem manyNodeReceiveCurve (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] Cp]
    (g₂ g₃ : L) (σ : V → F →+* Cp) (aff : B →+ Point ((markedShort g₂ g₃).baseChange F))
    (inj : Function.Injective aff)
    (M : WeierstrassCurve F) [M.IsElliptic] [((markedShort g₂ g₃).baseChange F).IsElliptic]
    (h1 : ((markedShort g₂ g₃).baseChange F).a₁ = 0)
    (h2 : ((markedShort g₂ g₃).baseChange F).a₂ = 0)
    (h3 : ((markedShort g₂ g₃).baseChange F).a₃ = 0)
    (h4 : ((markedShort g₂ g₃).baseChange F).a₄ = -M.c₄/48)
    (h6 : ((markedShort g₂ g₃).baseChange F).a₆ = -M.c₆/864)
    (a1 : ∀ v, ‖σ v M.a₁‖ ≤ 1) (a2 : ∀ v, ‖σ v M.a₂‖ ≤ 1)
    (a3 : ∀ v, ‖σ v M.a₃‖ ≤ 1) (a4 : ∀ v, ‖σ v M.a₄‖ ≤ 1)
    (a6 : ∀ v, ‖σ v M.a₆‖ ≤ 1)
    {N : ℕ} [NeZero N] (cop : ¬p ∣ N)
    (β : killedBy N B ≃+ ZMod N × ZMod N) (v : V) (Y : B)
    (e : Equiv.Perm (Fin 2 → ZMod N)) {J : Type} [Fintype J]
    (mark : J → B) (aux : J → Fin 3 → B)
    (u t : J → L) (hn : ∀ j, (2:ℕ) • aff (mark j) ≠ 0)
    (hu : ∀ j, markedX (aff (mark j)) = algebraMap L F (u j))
    (ht : ∀ j, markedY (aff (mark j)) = algebraMap L F (t j))
    (C : ℝ) (hc : 0 ≤ C) (hp : (p:ℝ)^12 ≤ Real.exp C)
    (fixed : ∀ j, ‖σ v (algebraMap L F (curveCoefficient (K:=fun _ : Unit => J)
      (fun _ => g₂) (fun _ => g₃) (fun _ => u) (fun _ => t) j))‖ ≤ Real.exp C) :
    ∃ bad : Finset (Fin 2 → ZMod N), bad.card ≤ 1 + 15 * Fintype.card J ∧
      ∀ z ∉ bad, let Q := Y + curveBoxTorsion β (e z)
      Q ≠ 0 ∧ ‖σ v (markedX (aff Q))‖ ≤ (p:ℝ)^12 ∧
      ‖σ v (markedY (aff Q))‖ ≤ Real.exp (4*C) ∧
      (∀ j, ‖σ v ((markedX (aff Q) - markedX (aff (mark j)))⁻¹)‖ ≤ Real.exp (4*C)) ∧
      ∀ j, ∀ a ∈ slopeWindow (mark j) (aux j), Q + a ≠ 0 ∧
        ‖σ v (markedX (aff (Q+a)))‖ ≤ (p:ℝ)^12 := by
  have haff (x y : B) := map_add aff x y
  have hneg (x : B) := map_neg aff x
  have hinst : instF = Classical.typeDecidableEq F := Subsingleton.elim _ _
  subst instF
  let window := insert (0:B) (univ.biUnion fun j => slopeWindow (mark j) (aux j))
  obtain ⟨bad,card,run⟩ := manyNodeReceiveDisk p g₂ g₃ σ aff inj M h1 h2 h3 h4 h6
    a1 a2 a3 a4 a6 cop β v Y window e
  refine ⟨bad,card.trans ?_,?_⟩
  · refine (card_insert_le _ _).trans ?_
    rw [Nat.add_comm 1]
    refine Nat.add_le_add (card_biUnion_le.trans ?_) le_rfl
    calc
      _ ≤ ∑ _j : J, (15:ℕ) := sum_le_sum fun j _ => hpSlopeCard _ _
      _ = _ := by simp [Nat.mul_comm]
  intro z hz Q
  have eq : markedX (E := (markedShort g₂ g₃).baseChange F) = gridAffineX (markedShort g₂ g₃) := by
    funext R
    cases R <;> rfl
  have bnd (a : B) (ha : a ∈ window) :
      Q + a ≠ 0 ∧ ‖σ v (markedX (aff (Q+a)))‖ ≤ (p:ℝ)^12 := by
    rw [eq]
    exact run z hz a ha
  have origin : Q ≠ 0 ∧ ‖σ v (markedX (aff Q))‖ ≤ (p:ℝ)^12 := by
    simpa only [add_zero] using bnd 0 (mem_insert_self _ _)
  have all (j : J) (a : B) (ha : a ∈ slopeWindow (mark j) (aux j)) :=
    bnd a (mem_insert_of_mem (mem_biUnion.mpr ⟨j,mem_univ _,ha⟩))
  have plus (j : J) := all j (mark j) (by simp [slopeWindow])
  have minus (j : J) := all j (-mark j) (by simp [slopeWindow])
  have nz {x : B} (h : x ≠ 0) : aff x ≠ 0 := fun hh => h (inj (hh.trans (map_zero _).symm))
  have good : Good (K:=fun _ : Unit => J) (fun _ => aff Q) (fun _ j => aff (mark j)) := by
    intro _
    refine ⟨nz origin.1,fun j => ⟨?_,?_⟩⟩
    · exact fun h => (minus j).1 (by rw [inj h,add_neg_cancel])
    · exact fun h => (plus j).1 (by rw [inj (h.trans (map_neg aff _).symm),neg_add_cancel])
  have out := markedPhysicalCurveReceive (K:=fun _ : Unit => J) g₂ g₃ 0 N
    (fun _ => aff Q) (fun _ j => aff (mark j)) (fun _ => 0) (fun _ _ => 0)
    (fun _ => u) (fun _ => t) good (fun _ => hn) (fun _ => hu) (fun _ => ht)
    (σ v) p 0 C hc hp (by simp [(Real.exp_pos C).le]) fixed
    (fun _ => by simpa using origin.2)
    (fun _ j => by simpa only [sub_zero,haff] using (plus j).2)
    (fun _ j => by simpa only [sub_zero,sub_eq_add_neg,haff,hneg] using (minus j).2)
  refine ⟨origin.1,origin.2,?_,?_,all⟩
  · have ey : markedY (aff Q) = gridAffineY (markedShort g₂ g₃) (aff Q) := by cases aff Q <;> rfl
    rw [ey]
    exact out _ (.inr (.inl ⟨(),rfl⟩))
  · intro j
    rw [eq]
    exact out _ (.inr (.inr ⟨(),j,rfl⟩))
#print axioms manyNodeReceiveCurve
end Q484.JointCrystal


