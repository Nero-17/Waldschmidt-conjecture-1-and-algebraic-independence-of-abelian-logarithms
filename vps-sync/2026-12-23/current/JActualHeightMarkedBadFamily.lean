import Q484.Height.BernardiBad
import Q484.Height.BernardiOpen
import JActualHeightMarkedIndependence
namespace Q484.Height
local instance markedBadPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
set_option maxHeartbeats 4500000

theorem actualMarkedBadFamily (W : WeierstrassCurve.Affine ℤ) (hW : W.Δ ≠ 0)
    {G I : Type*} [AddCommGroup G] [AddGroup.FG G] [Fintype I]
    (P : I → G) (T : AddSubgroup G)
    (ind : ∀ c : I → ℤ, (∑ i, c i • P i) ∈ T → ∀ i, c i = 0)
    (x : G → ℚ) (disc : G → Prop)
    (E : Option Nat.Primes → Type*) [∀ p, AddCommGroup (E p)]
    [∀ p, TopologicalSpace (E p)] [∀ p, IsTopologicalAddGroup (E p)]
    [∀ p, CompactSpace (E p)]
    (f : ∀ p, G →+ E p) (U : ∀ p, AddSubgroup (E p))
    (hop : ∀ p, IsOpen (U p : Set (E p)))
    (small : ∀ A, f none A ∈ U none → disc A)
    (pole : ∀ p : Nat.Primes, ¬ (W.map (Int.castRingHom (ZMod p.val))).IsElliptic →
      ∀ A, A ≠ 0 → f (some p) A ∈ U (some p) → bernardiVal p.val (x A) < 0) :
    ∃ m : ℕ, 0 < m ∧
      (∀ A : G, disc (m • A)) ∧
      (∀ i j, m • P i + m • P j ≠ 0) ∧
      (∀ p : Nat.Primes, ¬ (W.map (Int.castRingHom (ZMod p.val))).IsElliptic →
        ∀ i j, bernardiVal p.val (x (m • P i + m • P j)) < 0) := by
  classical
  obtain ⟨S,good⟩ := bernardi_bad W hW
  let bad := S.filter (fun p => ¬ (W.map (Int.castRingHom (ZMod p.val))).IsElliptic)
  let atPlace : Option (↥bad) → Option Nat.Primes := Option.map Subtype.val
  obtain ⟨m,hm,_,hd,hp⟩ := bernardi_open bad x disc (fun j => E (atPlace j))
    (fun j => f (atPlace j)) (fun j => U (atPlace j)) (fun j => hop (atPlace j))
    small (fun p => pole p.val (Finset.mem_filter.mp p.property).2)
  have ne := (actualMarkedIndependence P T ind m hm).2
  refine ⟨m,hm,fun A => hd _ ⟨A,rfl⟩,ne,?_⟩
  intro p hbad i j
  have mem : p ∈ bad := Finset.mem_filter.mpr ⟨by
    by_contra hn
    exact hbad (good p hn),hbad⟩
  exact hp p mem _ ⟨P i + P j, by change m • (P i + P j) = _; rw [smul_add]⟩ (ne i j)
end Q484.Height
