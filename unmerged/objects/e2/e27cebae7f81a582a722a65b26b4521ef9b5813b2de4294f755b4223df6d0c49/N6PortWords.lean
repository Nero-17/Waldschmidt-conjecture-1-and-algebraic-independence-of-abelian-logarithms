import Q484.Spectral.UnitTerminalFlux

namespace Q484.Spectral
open Real Q484.Tensor
open scoped Classical
noncomputable section
attribute [local instance] FixedPorts.positive LatticePorts.positive
set_option maxHeartbeats 1800000
variable {r R : ℕ} {J : Type} [Fintype J] (P : ∀ R, J → FixedPorts r R)
    {S : Type} [Fintype S] (snap : ↥(latticeLocations (P R)) → S)

abbrev N6Port (R : ℕ) :=
  Σ a : J, Σ j : ↥(P R a).sites, Fin (R^3) × ↥(freeChecks R (P R a).sites j.val)

def n6PortWords :
    (∀ s, incidenceBasis snap (latticeBoundaryAlphabet (P R)) s) ≃
    (∀ u : N6Port P R, ZMod (P R u.1).m) :=
  ((incidenceEquiv snap (latticeBoundaryAlphabet (P R))).symm.trans
    (latticeBoundaryEquivLocations (P R))).trans
    { toFun := fun b u => b u.1 u.2.2.1 u.2.1 u.2.2.2
      invFun := fun b a k j y => b ⟨a,j,k,y⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem n6PortBits :
    (∀ u : N6Port P R, 0 < Fintype.card (ZMod (P R u.1).m)) ∧
    (∑ u : N6Port P R, log (Fintype.card (ZMod (P R u.1).m)) / log 2) =
    ∑ s, log (Fintype.card (incidenceBasis snap (latticeBoundaryAlphabet (P R)) s)) / log 2 := by
  have hp (u : N6Port P R) : 0 < Fintype.card (ZMod (P R u.1).m) :=
    Fintype.card_pos_iff.mpr ⟨0⟩
  refine ⟨hp,?_⟩
  have h := Fintype.card_congr (n6PortWords P snap)
  rw [Fintype.card_pi, Fintype.card_pi] at h
  have h₁ (u : N6Port P R) (_ : u ∈ Finset.univ) :
      (Fintype.card (ZMod (P R u.1).m) : ℝ) ≠ 0 := by exact_mod_cast (hp u).ne'
  have h₂ (s : S) (_ : s ∈ Finset.univ) :
      (Fintype.card (incidenceBasis snap (latticeBoundaryAlphabet (P R)) s) : ℝ) ≠ 0 := by
    letI : Nonempty (incidenceBasis snap (latticeBoundaryAlphabet (P R)) s) :=
      ⟨fun _ _ _ _ _ => 0⟩
    exact_mod_cast Fintype.card_ne_zero
  rw [← Finset.sum_div, ← Finset.sum_div, ← Real.log_prod h₁, ← Real.log_prod h₂,
      ← Nat.cast_prod, ← Nat.cast_prod, h]

variable (i : J → Bool × ℝ → Fin r) (d : Bool × ℝ)
def n6IncomingPort (z : MeshInputLeg P i R d) : N6Port P R :=
  ⟨z.1,⟨z.2.1.val,(Finset.mem_erase.mp z.2.1.property).2⟩,z.2.2⟩

theorem n6IncomingProjection {x : Fin r → ℝ × ℝ}
    (H : MeshChamberData P x direction i) (hd : ∀ v ∈ directionWalls x, direction d v ≠ 0)
    (Y : (∀ s, incidenceBasis snap (latticeBoundaryAlphabet (P R)) s) → ℂ)
    (hb : Function.Bijective (fun z : {z // Y z ≠ 0} =>
      (latticeMeshEquiv (H.choice R d hd) snap z.val).2)) :
    Function.Bijective (fun z : {z // Y z ≠ 0} =>
      fun u : MeshInputLeg P i R d => n6PortWords P snap z.val (n6IncomingPort P i d u)) := by
  let q : latticeInputs (chamberPorts (P R) (H.choice R d hd)) ≃
      (∀ u : MeshInputLeg P i R d, ZMod (P R u.1).m) :=
    { toFun := fun b u => b u.1 u.2.2.1 u.2.1 u.2.2.2
      invFun := fun b a k j y => b ⟨a,j,k,y⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have eq : (fun z : {z // Y z ≠ 0} =>
      fun u : MeshInputLeg P i R d => n6PortWords P snap z.val (n6IncomingPort P i d u)) =
      (fun z : {z // Y z ≠ 0} => q (latticeMeshEquiv (H.choice R d hd) snap z.val).2) := by
    funext z u
    exact (meshInputCoordinate (H.choice R d hd) snap z.val u.2.2.1 u.1 u.2.1 u.2.2.2).symm
  rw [eq]
  exact q.bijective.comp hb

theorem n6PortSample {x : Fin r → ℝ × ℝ}
    (H : MeshChamberData P x direction i) (targets : Set ImageTarget) (y : S → ℝ × ℝ)
    (N h : ℕ) (rate cost C : ℝ)
    (sample : unitTerminalSample targets H y R snap N h rate cost C) :
    (∀ u : N6Port P R, 0 < Fintype.card (ZMod (P R u.1).m)) ∧
    (∑ u : N6Port P R, log (Fintype.card (ZMod (P R u.1).m)) / log 2) ≤ C * N ∧
    let D := incidenceBasis snap (latticeBoundaryAlphabet (P R))
    0 ≤ cost ∧
    ∃ Y V : (∀ s, D s) → ℂ, Y ≠ 0 ∧ V ≠ 0 ∧
      (∀ z, Y z = 0 ∨ Y z = 1 ∨ Y z = -1) ∧
      (∀ t, (∀ v ∈ directionWalls x, direction t v ≠ 0) →
        Function.Bijective (fun z : {z // Y z ≠ 0} =>
          fun u : MeshInputLeg P i R t => n6PortWords P snap z.val (n6IncomingPort P i t u))) ∧
      (∀ z, ∃ p a : ℤ, Y z = V z + ((2 ^ ⌈rate * N⌉₊ * (p : ℝ) : ℝ) : ℂ) +
        (((a : ℝ) / 2 ^ h : ℝ) : ℂ) ∧ |(a : ℝ) / 2 ^ h| ≤ (2 : ℝ)^(-(rate * N))) ∧
      ∀ T ∈ targets, ∀ q : S → T.Y,
        (∀ a b, T.dist (q a) (q b) ≤ cartesianLength (y a) (y b)) →
        T.cost S q D V ≤ cost := by
  obtain ⟨hc,bits,Y,V,hy,hv,sign,bij,approx,price⟩ := sample
  obtain ⟨pos,eq⟩ := n6PortBits P snap
  exact ⟨pos,eq.trans_le bits,hc,Y,V,hy,hv,sign,
    fun t ht => n6IncomingProjection P snap i t H ht Y (bij t ht),approx,price⟩

#print axioms n6PortSample
theorem n6IncomingPort_injective :
    Function.Injective (n6IncomingPort P (R:=R) i d) := by
  rintro ⟨a,⟨j,hj⟩,k,y⟩ ⟨b,⟨l,hl⟩,m,w⟩ h
  simp only [n6IncomingPort] at h
  cases h
  rfl

theorem n6PortLocation (x : Fin r → ℝ × ℝ) (origin : ℝ × ℝ)
    (hR : 0 < R) {δ : ℝ} (hδ : 0 < δ) (z : MeshInputLeg P i R d) :
    let u := n6IncomingPort P i d z
    (latticeMeshMap (P R) x origin hR hδ
      (latticeFreeLocation (P R) u.1 u.2.1 u.2.2.2)).val =
      sweepSnap δ ((R:ℝ)⁻¹ • latticePoint x origin z.2.2.2.val) := rfl

#print axioms n6IncomingPort_injective
#print axioms n6PortLocation
#print axioms n6PortBits
#print axioms n6IncomingProjection
end
end Q484.Spectral


