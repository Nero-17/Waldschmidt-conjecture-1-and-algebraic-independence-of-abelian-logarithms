import Q484.HeightFull.OrbitShiftRates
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

def orbitShiftPosition (x : Rows) (j : J) (a : A) : B :=
  match j with
  | .inl i => (x (e.symm .scalar)).val • p Q i + (b.symm (-a)).val
  | .inr _ => t (β.symm a).val

theorem orbitShiftPosition_inj (ht : Function.Injective t) (x : Rows) (j : J) :
    Function.Injective (orbitShiftPosition e Q β b p t x j) := by
  intro a a' h
  cases j with
  | inl i =>
    change _ + (b.symm (-a)).val = _ + (b.symm (-a')).val at h
    exact neg_injective (b.symm.injective (Subtype.ext (add_left_cancel h)))
  | inr _ => exact β.symm.injective (Subtype.ext (ht h))

def orbitShiftActual (x : Rows) (j : J) : B :=
  match j with
  | .inl i => p (orbitMarkedPoint Q basis (x ∘ e.symm)) i
  | .inr sj => t (orbitPurePoint β (x ∘ e.symm) sj.1 sj.2)

include row in
theorem orbitShiftPosition_eq (x y : Rows) (hy : y (e.symm .scalar) = 0) (j : J) :
    orbitShiftPosition e Q β b p t x j (orbitShiftPair e j (x+y)) =
      orbitShiftActual e Q basis β p t (x+y) j := by
  rcases j with i | ⟨s,j⟩
  · let w := (x+y) ∘ e.symm
    let z := (columnSplit I N w).1.2
    have h := congrArg (fun f => f i) (row (basis.symm z))
    rw [basis.apply_symm_apply] at h
    have hh : (b.symm (z.1 i)).val = p (basis.symm z).val i := by
      change z.1 i = (coordinateKilledBy N I b (torsionProjection N p (basis.symm z))) i at h
      rw [h]
      exact congrArg Subtype.val (b.symm_apply_apply
        (⟨(torsionProjection N p (basis.symm z)).val i,
          congrFun (show N • (torsionProjection N p (basis.symm z)).val = 0 from
            (torsionProjection N p (basis.symm z)).property) i⟩ : killedBy N B))
    change (x (e.symm .scalar)).val • p Q i + (b.symm (z.1 i)).val =
      p ((x (e.symm .scalar) + y (e.symm .scalar)).val • Q + (basis.symm z).val) i
    rw [hh,hy,add_zero,map_add,map_nsmul]
    rfl
  · cases s <;> rfl

include row in
theorem orbitShiftActual_loci (ht : Function.Injective t) (x : Rows) (bad : Finset Rows)
    (poles : J → Finset B)
    (cover : ∀ z ∈ bad, ∃ j, orbitShiftActual e Q basis β p t z j ∈ poles j) :
    ∃ loci : J → Finset A, (∑ j, (loci j).card) ≤ ∑ j, (poles j).card ∧
      ∀ y : Rows, y (e.symm .scalar) = 0 → (∀ j, y (e.symm (.center j)) = 0) →
        x+y ∈ bad → ∃ j, orbitShiftPair e j (x+y) ∈ loci j := by
  refine orbitShiftForbidden e bad x (orbitShiftPosition e Q β b p t x)
    (orbitShiftPosition_inj e Q β b p t ht x) poles ?_
  intro y hy _ hb
  obtain ⟨j,hj⟩ := cover _ hb
  exact ⟨j,by rw [orbitShiftPosition_eq e Q basis β b p t row x y hy]; exact hj⟩

include row in
theorem orbitShiftActual_slice (ht : Function.Injective t) (x : Rows) (bad : Finset Rows)
    (poles : J → Finset B)
    (cover : ∀ z ∈ bad, z (e.symm .scalar) = x (e.symm .scalar) → ∃ j, orbitShiftActual e Q basis β p t z j ∈ poles j) :
    ∃ loci : J → Finset A, (∑ j, (loci j).card) ≤ ∑ j, (poles j).card ∧
      ∀ y : Rows, y (e.symm .scalar) = 0 → (∀ j, y (e.symm (.center j)) = 0) →
        x+y ∈ bad → ∃ j, orbitShiftPair e j (x+y) ∈ loci j := by
  refine orbitShiftForbidden e bad x (orbitShiftPosition e Q β b p t x)
    (orbitShiftPosition_inj e Q β b p t ht x) poles ?_
  intro y hy _ hb
  obtain ⟨j,hj⟩ := cover _ hb (by simp [hy])
  exact ⟨j,by rw [orbitShiftPosition_eq e Q basis β b p t row x y hy]; exact hj⟩

include row in
theorem orbitShiftActual_receive (ht : Function.Injective t) (x : Rows) (bad : Finset Rows)
    (poles : J → Finset B) {δ : ℝ} (hd : δ ≤ 1) (hn : (∑ j, (poles j).card) ≤ N)
    (cover : ∀ z ∈ bad, z (e.symm .scalar) = x (e.symm .scalar) → ∃ j, orbitShiftActual e Q basis β p t z j ∈ poles j) :
    (univ.filter fun a : J → A => x + orbitShiftRow e a ∈ bad).card * ⌊(N:ℝ)^δ⌋₊ ≤
      Fintype.card (J → A) := by
  obtain ⟨loci,hl,hc⟩ := orbitShiftActual_slice e Q basis β b p t row ht x bad poles cover
  have hq : ⌊(N:ℝ)^δ⌋₊ ≤ N := by
    have h : (N:ℝ)^δ ≤ N := (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast (show 1 ≤ N from NeZero.pos N)) hd).trans_eq (Real.rpow_one _)
    simpa using Nat.floor_mono h
  exact orbitShiftRate e bad x _ loci (by rw [pow_two]; exact Nat.mul_le_mul (hl.trans hn) hq)
    (fun a => hc _ (by simp [orbitShiftRow]) (by simp [orbitShiftRow]))

end
#print axioms orbitShiftActual_receive
#print axioms orbitShiftActual_loci
end Q484.Height

