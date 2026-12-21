import Q484.MixedSlots.ThreeShiftColumn

namespace Q484.MixedSlots
open Q484.Height Q484.JointCrystal Q484.CrystalFull
attribute [local instance] weierstrassAction
noncomputable section
variable {A I : Type} [Fintype A] {d N ℓ : ℕ}

def threeShiftColumnN6 {R : Type} [CommRing R]
    (E : A → Matrix (Fin d) (Fin 2) R) (P : A → Matrix (Fin 2) (Fin d) R)
    (B : A → Matrix (Fin 2) (Fin 2) R) : Matrix (Fin d) (Fin d) R :=
  1 + ∑ a, E a * (B a - 1) * P a

theorem threeShiftColumnMapN6 {R S : Type} [CommRing R] [CommRing S]
    (φ : R →+* S)
    (E : A → Matrix (Fin d) (Fin 2) R) (P : A → Matrix (Fin 2) (Fin d) R)
    (B : A → Matrix (Fin 2) (Fin 2) R) :
    (threeShiftColumnN6 E P B).map φ =
      threeShiftColumnN6 (fun a => (E a).map φ) (fun a => (P a).map φ)
        (fun a => (B a).map φ) := by
  change φ.mapMatrix (threeShiftColumnN6 E P B) = _
  unfold threeShiftColumnN6
  rw [map_add, map_one, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  change (E a * (B a - 1) * P a).map φ = _
  rw [Matrix.map_mul, Matrix.map_mul]
  have h : (B a - 1).map φ = (B a).map φ - 1 := by
    change φ.mapMatrix (B a - 1) = _
    rw [map_sub, map_one]
    rfl
  rw [h]

theorem threeShiftColumnReduceN6 {K L : Type} [Field K] [Field L] [Algebra K L]
    [DecidableEq L] [Algebra L ℂ] {C : I → WeierstrassCurve.Affine K}
    (b : ∀ i, CurveBetti (C i) L) (tag : A → I)
    [NeZero N] (hℓ : ℓ ≠ 0) (hd : ℓ ∣ N)
    (E : A → Matrix (Fin d) (Fin 2) (ZMod N))
    (P : A → Matrix (Fin 2) (Fin d) (ZMod N))
    {G : Type} [Group G] (U : G →* (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    (γ : G) (g : L ≃ₐ[K] L)
    (hU : (U γ).val = threeShiftColumnN6 E P
      (fun a => (b (tag a)).finiteMatrix N (NeZero.ne N) g)) :
    (threeShiftMatrix U hd γ).val =
      threeShiftColumnN6 (fun a => (E a).map (ZMod.castHom hd (ZMod ℓ)))
        (fun a => (P a).map (ZMod.castHom hd (ZMod ℓ)))
        (fun a => (b (tag a)).finiteMatrix ℓ hℓ g) := by
  change (U γ).val.map (ZMod.castHom hd (ZMod ℓ)) = _
  rw [hU, threeShiftColumnMapN6]
  congr 1
  funext a
  exact (b (tag a)).finiteReduce hℓ (NeZero.ne N) hd g

#print axioms threeShiftColumnMapN6
#print axioms threeShiftColumnReduceN6
end
end Q484.MixedSlots
