import Q484.Local.ChartCartier
import Q484.Local.HyperplaneOverlap

open CategoryTheory AlgebraicGeometry Q484.Projection.ProjectiveChart Q484.Local
namespace Q484.PackSeven
noncomputable section
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

variable {X Y : Scheme.{0}} {I K : Type} [Field K]

abbrev poleRes6 {V W : X.Opens} (h : W ≤ V) : Γ(X,V) ⟶ Γ(X,W) :=
  X.presheaf.map (homOfLE h).op

private theorem poleRes6_trans {V W T : X.Opens} (h : W ≤ V) (g : T ≤ W)
    (a : Γ(X,V)) : poleRes6 g (poleRes6 h a) = poleRes6 (g.trans h) a := by
  unfold poleRes6
  rw [← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

private theorem poleRes6_ext [AlgebraicGeometry.IsIntegral X] {D V : X.Opens}
    (hn : Nonempty D) {a b : Γ(X,V)}
    (h : poleRes6 (inf_le_left : V ⊓ D ≤ V) a =
      poleRes6 (inf_le_left : V ⊓ D ≤ V) b) : a = b := by
  by_cases hv : Nonempty V
  · obtain ⟨v⟩ := hv
    obtain ⟨d⟩ := hn
    obtain ⟨x,hx⟩ := nonempty_preirreducible_inter V.isOpen D.isOpen
      ⟨v.val,v.property⟩ ⟨d.val,d.property⟩
    exact map_injective_of_isIntegral X (homOfLE (inf_le_left : V ⊓ D ≤ V))
      (H := ⟨⟨x, hx⟩⟩) h
  · have he : V = ⊥ := by
      apply le_antisymm _ bot_le
      intro x hx
      exact (hv ⟨⟨x,hx⟩⟩).elim
    subst V
    exact Subsingleton.elim _ _

variable (f : X ⟶ space I K)

def poleMatch6 (k l : I) (M : ℕ) (a : Γ(X,f ⁻¹ᵁ U K k)) (b : Γ(X,f ⁻¹ᵁ U K l)) : Prop :=
  let V := f ⁻¹ᵁ U K k
  let W := f ⁻¹ᵁ U K l
  poleRes6 (inf_le_left : V ⊓ W ≤ V) a =
    (poleRes6 (inf_le_left : V ⊓ W ≤ V) (hyperplaneEq f k l)) ^ M *
      poleRes6 (inf_le_right : V ⊓ W ≤ W) b

private theorem poleMatch6_restrict {k l : I} {M : ℕ}
    {a : Γ(X,f ⁻¹ᵁ U K k)} {b : Γ(X,f ⁻¹ᵁ U K l)}
    (h : poleMatch6 f k l M a b) {T : X.Opens}
    (hk : T ≤ f ⁻¹ᵁ U K k) (hl : T ≤ f ⁻¹ᵁ U K l) :
    poleRes6 hk a = (poleRes6 hk (hyperplaneEq f k l)) ^ M * poleRes6 hl b := by
  dsimp only [poleMatch6] at h
  have e := congrArg (fun s => poleRes6 (le_inf hk hl) s) h
  change poleRes6 (le_inf hk hl) _ = poleRes6 (le_inf hk hl) _ at e
  rw [map_mul, map_pow, poleRes6_trans, poleRes6_trans, poleRes6_trans] at e
  exact e

theorem n6HyperplanePoleFamily [AlgebraicGeometry.IsIntegral X] [IsClosedImmersion f]
    (c : I) (j : Y ⟶ X) [IsClosedImmersion j] (cut : HyperplaneCut f c j)
    (hn : Nonempty (f ⁻¹ᵁ U K c)) (M : ℕ) (z : Γ(X,f ⁻¹ᵁ U K c)) :
    (∀ k : I, ∃ a : Γ(X,f ⁻¹ᵁ U K k), poleMatch6 f k c M a z) ↔
      ∃! r : (k : I) → Γ(X,f ⁻¹ᵁ U K k),
        r c = z ∧ ∀ k l, poleMatch6 f k l M (r k) (r l) := by
  have hcart := hyperplane_cartier f c j hn cut
  constructor
  · intro h
    choose r hr using h
    refine ⟨r, ⟨?_, ?_⟩, ?_⟩
    · apply poleRes6_ext hn
      have he : hyperplaneEq f c c = 1 := by
        unfold hyperplaneEq
        rw [ratio_diag, map_one, map_one]
      have e := poleMatch6_restrict f (hr c)
        (inf_le_left : (f ⁻¹ᵁ U K c) ⊓ (f ⁻¹ᵁ U K c) ≤ _) inf_le_right
      rw [he, map_one, one_pow, one_mul] at e
      exact e
    · intro k l
      let V := f ⁻¹ᵁ U K k
      let W := f ⁻¹ᵁ U K l
      let D := f ⁻¹ᵁ U K c
      let T := (V ⊓ W) ⊓ D
      have hk : T ≤ V := inf_le_left.trans inf_le_left
      have hl : T ≤ W := inf_le_left.trans inf_le_right
      have hc : T ≤ D := inf_le_right
      have ht : poleRes6 hk (hyperplaneEq f k c) =
          poleRes6 hk (hyperplaneEq f k l) * poleRes6 hl (hyperplaneEq f l c) :=
        hyperplaneTransition f k l c hk hl
      dsimp only [poleMatch6]
      apply poleRes6_ext hn
      rw [map_mul, map_pow, poleRes6_trans, poleRes6_trans, poleRes6_trans,
        poleMatch6_restrict f (hr k) hk hc, poleMatch6_restrict f (hr l) hl hc,
        ht, mul_pow, mul_assoc]
    · rintro s ⟨hs, hs'⟩
      funext k
      have eq := hs' k c
      rw [hs] at eq
      apply poleRes6_ext hn
      have eqr := hr k
      dsimp only [poleMatch6] at eq eqr
      exact eq.trans eqr.symm
  · rintro ⟨r, ⟨hr, h⟩, _⟩ k
    have eq := h k c
    rw [hr] at eq
    exact ⟨r k, eq⟩

#print axioms n6HyperplanePoleFamily
end
end Q484.PackSeven
