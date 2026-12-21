import JActualSecond17
namespace Q484.Native1421
theorem third17IncrementAcrossEmbeddings {ι R S Node Emb : Type*}
    [Fintype ι] [DecidableEq ι] [CommRing R] [CommRing S]
    (τ : R) (M : Node → Emb → Matrix ι ι R)
    (D : Emb → Matrix ι ι R) (K : Node → Matrix ι ι R)
    (hτ : IsUnit τ)
    (h : ∀ a ρ, (D ρ * K a) * M a ρ = τ • (1 : Matrix ι ι R))
    (σ : R →+* S) :
    ∀ a ρ, σ τ • ((M a ρ).map σ)⁻¹ = (D ρ).map σ * (K a).map σ := by
  refine incrementFromProduct (σ τ) (fun a ρ => (M a ρ).map σ)
    (fun ρ => (D ρ).map σ) (fun a => (K a).map σ) (hτ.map σ) ?_
  intro a ρ
  have he := congrArg σ.mapMatrix (h a ρ)
  rw [map_mul,map_mul] at he
  refine he.trans ?_
  ext i j
  change σ ((τ • (1 : Matrix ι ι R)) i j) = _
  by_cases hij : i = j <;> simp [Matrix.one_apply,hij]
end Q484.Native1421
