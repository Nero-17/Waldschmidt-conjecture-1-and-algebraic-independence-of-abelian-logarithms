import Q484.Readout.CDShear
namespace Q484.Readout
open Matrix Q484.Main

theorem u11_original_shear {ι A G : Type} [Fintype ι] [DecidableEq ι]
    [AddCommGroup A] [Group G] [DistribMulAction G A]
    {N ℓ : ℕ} [NeZero N] [Fact ℓ.Prime] (hd : ℓ ∣ N)
    (τ : G) (Q : A) (label : (ι → ZMod N) →+ A)
    (Uσ : ι → ZMod N) (fixed : ∀ y : A, N • y = 0 → τ • y = y)
    (shift : τ • Q - Q = label Uσ)
    (u : ι → ZMod ℓ) (red : (fun i => ZMod.castHom hd (ZMod ℓ) (Uσ i)) = u)
    (x : ℕ) (v : ι → ZMod N) (S : ι → ι → ZMod N) :
    τ • (x • Q + label v) = x • Q + label (v + x • Uσ) ∧
    (∀ i, τ • label (S i) = label (S i)) ∧
    residueRow hd x (v + x • Uσ) S = coordinateShear u (residueRow hd x v S) ∧
    ∀ (k : ℕ) (b : ι → ℤ), (∀ i, (b i : ZMod ℓ) = u i) →
      (intTensorShear k b).map (Int.castRingHom (ZMod ℓ)) *ᵥ
        pureCoordinates k (residueRow hd x v S) =
        pureCoordinates k (residueRow hd x (v + x • Uσ) S) := by
  obtain ⟨row,cols⟩ := kummer_row_action τ Q label fixed shift x v S
  have he := residueRow_shear hd red x v S
  refine ⟨row,cols,he,?_⟩
  intro k b hb
  rw [intTensorShear_mod_pure,he,show (fun i => (b i : ZMod ℓ)) = u from funext hb]

end Q484.Readout
