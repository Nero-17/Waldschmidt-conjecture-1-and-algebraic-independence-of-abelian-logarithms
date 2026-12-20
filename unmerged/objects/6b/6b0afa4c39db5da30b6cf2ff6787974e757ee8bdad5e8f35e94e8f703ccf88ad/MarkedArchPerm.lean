import Q484.HeightFull.MarkedArchPermBase
import Q484.HeightFull.OrbitShiftArch
import Q484.HeightFull.OrbitBaseJetGrid
import Q484.HeightFull.MarkedDeletion

namespace Q484.Height
open Q484.Crystal MarkedProjection
set_option maxHeartbeats 2000000
variable {I B H V : Type} [LinearOrder I] [AddCommGroup B] [AddCommGroup H]
    [AddCommGroup V] {N d : ℕ} [NeZero N]
local notation "A" => (ZMod N × ZMod N)
local notation "Rows" => (Fin d → ZMod N)
local notation "J" => (I ⊕ (Bool × Fin 2))

theorem markedArchPerm (e : Fin d ≃ Col I (PairIndex I))
    (Q : V) (basis : killedBy N V ≃+ TorsionCoords I N)
    (β : killedBy N B ≃+ A) (base : V →+ (I → B))
    (compat : ∀ t i, base (basis.symm t).val i = (β.symm (t.1 i)).val)
    (u : ℂ →+ H) (emb : B →+ H) (hemb : Function.Injective emb)
    (Λ : ℤ × ℤ →+ ℂ) (onto : Function.Surjective u) (hinj : Function.Injective Λ)
    (exactness : ∀ w, u w = 0 ↔ ∃ a, Λ a = w) (ω₁ ω₂ : ℂ)
    (period_eq : ∀ k, Λ k = k.1 * ω₁ + k.2 * ω₂) (x : Rows) :
    ∃ (shift : J → ℂ) (perm : J → Equiv.Perm A), ∀ (a : J → A) (j : J),
      let y := x + orbitShiftRow e a
      let z := perm j (orbitShiftPair e j y)
      u (shift j + ((z.1.val:ℝ)/N) • ω₁ + ((z.2.val:ℝ)/N) • ω₂) =
        emb (combined (base (orbitMarkedPoint Q basis (y ∘ e.symm)))
          (orbitPurePoint β (y ∘ e.symm)) j) := by
  obtain ⟨p,hp⟩ := markedArchPermBase β u emb hemb Λ onto hinj exactness ω₁ ω₂ period_eq
  choose s hs using fun i => onto (emb (base ((x (e.symm .scalar)).val • Q) i))
  refine ⟨Sum.elim s (fun _ => 0),Sum.elim (fun _ => (Equiv.neg A).trans p)
    (fun _ => p),fun a j => ?_⟩
  let y := x + orbitShiftRow e a
  have h : y (e.symm .scalar) = x (e.symm .scalar) := by
    simp [y,orbitShiftRow]
  dsimp only
  rw [add_assoc,map_add]
  rcases j with i | ⟨side,j⟩
  · change u (s i) + u _ = emb (base (orbitMarkedPoint Q basis (y ∘ e.symm)) i)
    rw [hs]
    unfold orbitMarkedPoint
    dsimp only
    rw [map_add base,Pi.add_apply,compat,map_add emb]
    change _ = emb (base ((y (e.symm .scalar)).val • Q) i) + _
    rw [h]
    exact congrArg (_ + ·) (hp (-(orbitShiftPair e (.inl i) y)))
  · change u 0 + u _ = emb (orbitPurePoint β (y ∘ e.symm) side j)
    rw [map_zero,zero_add]
    cases side
    · exact hp (purePair e false j y)
    · exact hp (purePair e true j y)
#print axioms markedArchPerm
end Q484.Height
