import Q484.HeightFull.OrbitShiftPosition
import Q484.Height.PureTorsion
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
  (row : ∀ z, (basis z).1 = coordinateKilledBy N I b (torsionProjection N p z))

theorem torsion_ball_poles (H : AddSubgroup B)
    (hN : ∀ z ∈ H, N • z = 0 → z = 0) (base : B) (D : Finset B) :
    ∃ poles : Finset B, poles.card ≤ D.card ∧
      ∀ z : B, N • z = N • base → (∃ c ∈ D, z - c ∈ H) → z ∈ poles := by
  have ex (c : B) : ∃ w : B, ∀ z : B, N • z = N • base → z - c ∈ H → z = w := by
    by_cases h : ∃ z : B, N • z = N • base ∧ z-c ∈ H
    · obtain ⟨w,hw,hw'⟩ := h
      refine ⟨w,fun z hz hz' => sub_eq_zero.mp (hN (z-w) ?_ ?_)⟩
      · simpa using H.sub_mem hz' hw'
      · rw [smul_sub,hz,hw,sub_self]
    · exact ⟨0,fun z hz hz' => (h ⟨z,hz,hz'⟩).elim⟩
  choose pole hp using ex
  refine ⟨D.image pole,card_image_le,?_⟩
  rintro z hz ⟨c,hc,he⟩
  exact mem_image.mpr ⟨c,hc,(hp c z hz he).symm⟩

theorem orbitShiftActual_nsmul (x y : Rows) (hy : y (e.symm .scalar) = 0) (j : J) :
    N • orbitShiftActual e Q basis β p t (x+y) j =
      N • orbitShiftActual e Q basis β p t x j := by
  cases j with
  | inl i =>
    have h (z : Rows) : N • orbitShiftActual e Q basis β p t z (.inl i) =
        p (N • ((z (e.symm .scalar)).val • Q)) i := by
      let a := basis.symm (columnSplit I N (z ∘ e.symm)).1.2
      change (N • p ((z (e.symm .scalar)).val • Q + a.val)) i = _
      rw [← map_nsmul,smul_add,show N • a.val = 0 from a.property,add_zero]
    rw [h,h,Pi.add_apply,hy,add_zero]
  | inr u =>
    have h (z : Rows) : N • orbitShiftActual e Q basis β p t z (.inr u) = 0 := by
      change N • t (orbitPurePoint β (z ∘ e.symm) u.1 u.2) = 0
      rw [← map_nsmul]
      cases u with
      | mk s k =>
        cases s <;> exact (congrArg t (show N • (β.symm _).val = 0 from
          (β.symm _).property)).trans (map_zero t)
    rw [h,h]

theorem orbitShiftBallCover (x : Rows) (H : AddSubgroup B)
    (hN : ∀ z ∈ H, N • z = 0 → z = 0) (D : J → Finset B) (bad : Finset Rows)
    (cover : ∀ z ∈ bad, ∃ j, ∃ c ∈ D j, orbitShiftActual e Q basis β p t z j - c ∈ H) :
    ∃ poles : J → Finset B, (∑ j, (poles j).card) ≤ ∑ j, (D j).card ∧
      ∀ y : Rows, y (e.symm .scalar) = 0 → (∀ j, y (e.symm (.center j)) = 0) →
        x+y ∈ bad → ∃ j, orbitShiftActual e Q basis β p t (x+y) j ∈ poles j := by
  choose poles size spec using fun j =>
    torsion_ball_poles H hN (orbitShiftActual e Q basis β p t x j) (D j)
  refine ⟨poles,sum_le_sum (fun j _ => size j),?_⟩
  intro y hy _ hb
  obtain ⟨j,hj⟩ := cover _ hb
  exact ⟨j,spec j _ (orbitShiftActual_nsmul e Q basis β p t x y hy j) hj⟩

end
end Q484.Height
