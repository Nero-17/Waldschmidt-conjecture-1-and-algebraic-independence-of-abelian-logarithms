import Q484.SignedDirection.InjectActualJoint
namespace Q484.Signed
open Module Matrix PowerSeries Q484.Height Q484.HeightGrid
open scoped Matrix Classical TensorProduct
variable (Wq : WeierstrassCurve.Affine ℚ) [Module.Finite ℤ Wq.Point]
local notation "MW" => (ℚ ⊗[ℤ] Wq.Point)
local notation "tors" => (Nat.card (Submodule.torsion ℤ Wq.Point))
local notation "rkMW" => (finrank ℤ Wq.Point)
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192

theorem simultaneousDirections82_injective_lines {L : Type} {p : ℕ} [Fact p.Prime] [Field L] [CharZero L]
    (q : Wq.Point →+ ℚ_[p]) {height : Wq.Point → ℚ_[p]} (incl : ℚ_[p] →ₐ[ℚ] L)
    {localHeight : Wq.Point → ℚ_[p]} (hhgt : BernardiNormalized localHeight height)
    (base : Basis (Fin (finrank ℤ Wq.Point)) ℤ (Wq.Point ⧸ Submodule.torsion ℤ Wq.Point))
    (points : Fin (finrank ℤ Wq.Point) → Wq.Point)
    (lifted : ∀ i, (Submodule.torsion ℤ Wq.Point).mkQ (points i) = base i)
    (inj : SimultaneousDirections82 Wq q incl hhgt base points lifted)
    {W : Type} [AddCommGroup W] [Module L W]

    (ω η : W) (e : W ≃ₗ[L] (Fin 2 → L)) (heω : e ω = ![1,0]) (heη : e η = ![0,1])
    (d : L) (hd : d ≠ 0)
    (pair : W →ₗ[L] W →ₗ[L] L) (pω : pair ω ω = 0) (pη : pair η η = 0)
    (pωη : pair ω η = d) (pηω : pair η ω = -d)
    : ∃ R : Submodule ℚ MW → W,
      (∀ U : Submodule ℚ MW, regulatorPairing (mordellLog q incl) (mordellHeight hhgt incl)
        ω η pair (Module.finBasis ℚ U) (R U) 1) ∧
      (∀ U : Submodule ℚ MW, U ≠ ⊥ → R U ≠ 0) ∧
      (∀ {κ : Type} [Fintype κ] [DecidableEq κ] {U : Submodule ℚ MW}
        (c : Basis κ ℚ U), U ≠ ⊥ → ∀ x : W, ∀ m : L, m ≠ 0 →
        regulatorPairing (mordellLog q incl) (mordellHeight hhgt incl) ω η pair c x m →
        ∃ t : L, t ≠ 0 ∧ x = t • R U) ∧
      Function.Injective (fun U : {U : Submodule ℚ MW // U ≠ ⊥} =>
        Submodule.span L ({R U.val} : Set W)) := by
  obtain ⟨R, hR, hn, hc, hi⟩ := inj ω η e heω heη d hd pair pω pη pωη pηω
  refine ⟨R, hR, hn, hc, ?_⟩
  intro U V heq
  apply Subtype.ext
  apply (hi U.val V.val U.property V.property).mp
  change Submodule.span L ({R U.val} : Set W) = Submodule.span L ({R V.val} : Set W) at heq
  have hm : R U.val ∈ Submodule.span L ({R V.val} : Set W) := by
    rw [← heq]
    exact Submodule.subset_span (Set.mem_singleton _)
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hm
  refine ⟨a, ?_, ha.symm⟩
  intro hz
  apply hn U.val U.property
  rw [← ha, hz, zero_smul]

#print axioms simultaneousDirections82_injective_lines
end Q484.Signed
