import Q484.Refs25.TorsionBase
import Q484.Refs25.TorsionProduct
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.Local

theorem fwKernelFiber {G : Type} [CommGroup G] (N : ℕ) (x b : G) :
    x ^ N = b ^ N ↔ ∃ z : G, z ^ N = 1 ∧ x = b * z := by
  constructor
  · intro h
    exact ⟨b⁻¹*x, by rw [mul_pow,inv_pow,h,inv_mul_cancel],
      (mul_inv_cancel_left b x).symm⟩
  · rintro ⟨z,hz,rfl⟩
    rw [mul_pow,hz,mul_one]

variable {K L : Type} [Field K] [NumberField K] [Field L] [CharZero L] [IsAlgClosed L]
  (A : AbelianVariety K) (s : Spec (.of L) ⟶ Spec (.of K))

theorem fwKernelTransport (k a : ℕ) (W : Set (fwBase A s k))
    [GrpObj (Over.mk (pullback.snd (incidencePower (Fin k) A.variety).hom s))]
    [IsCommMonObj (Over.mk (pullback.snd (incidencePower (Fin k) A.variety).hom s))]
    (Z : Over (Spec (.of L)))
    (j : Z ⟶ Over.mk (pullback.snd (incidencePower (Fin k) A.variety).hom s))
    [Mono j]
    (support : ∀ x : fieldSource L ⟶ Over.mk (pullback.snd (incidencePower (Fin k) A.variety).hom s),
      x.left (⊥ : PrimeSpectrum L) ∈ W ↔ ∃! z : fieldSource L ⟶ Z, z ≫ j = x)
    (powers : ∀ N u, (fwPointEquiv A s k u)^N =
      fwPointEquiv A s k (fwProductPow A s k N u))
    (fw : ∃ C : ℕ, ∀ N : ℕ, 0 < N →
      ∀ b : fieldSource L ⟶ Over.mk (pullback.snd (incidencePower (Fin k) A.variety).hom s),
      ∃ T : Finset (fieldSource L ⟶ Over.mk (pullback.snd (incidencePower (Fin k) A.variety).hom s)),
      (∀ x, x ∈ T ↔ (∃ z : fieldSource L ⟶ Z, z ≫ j = x) ∧
        ∃ v, v^N = 1 ∧ x = b * v) ∧ T.card ≤ C * N^(2*a)) :
    ∃ C : ℕ, (k = 0 → C = 1) ∧ ∀ N : ℕ, 0 < N →
      ∀ b : Fin k → (Over.mk s ⟶ A.variety),
      ∃ T : Finset (Fin k → (Over.mk s ⟶ A.variety)),
      (∀ u, u ∈ T ↔ (∀ i, u i ^ N = b i ^ N) ∧ fwEval A s k u ∈ W) ∧
      T.card ≤ C * N^(2*a) := by
  classical
  by_cases hk : k = 0
  · subst k
    refine ⟨1,fun _ => rfl,?_⟩
    intro N hN b
    refine ⟨({b} : Finset (Fin 0 → (Over.mk s ⟶ A.variety))).filter (fun u => fwEval A s 0 u ∈ W),?_,?_⟩
    · intro u
      have hu : u = b := Subsingleton.elim _ _
      subst u
      simp
    · exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_singleton,one_mul]; exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hN.ne'))
  obtain ⟨C,hC⟩ := fw
  refine ⟨C,fun h => (hk h).elim,?_⟩
  intro N hN b
  let e := (fwProductEquiv A s k).symm.trans (fwPointEquiv A s k)
  obtain ⟨T,hT,hcard⟩ := hC N hN (e b)
  refine ⟨T.map e.symm.toEmbedding,?_,by simpa using hcard⟩
  intro u
  have mem : u ∈ T.map e.symm.toEmbedding ↔ e u ∈ T := by
    rw [Finset.mem_map]
    constructor
    · rintro ⟨x,hx,rfl⟩
      simpa using hx
    · exact fun hu => ⟨e u,hu,e.symm_apply_apply u⟩
  rw [mem,hT,← fwKernelFiber]
  have hpow : e u ^ N = e b ^ N ↔ ∀ i, u i ^ N = b i ^ N := by
    change (fwPointEquiv A s k (Pi.lift u)) ^ N =
      (fwPointEquiv A s k (Pi.lift b)) ^ N ↔ _
    rw [powers,powers,(fwPointEquiv A s k).injective.eq_iff]
    exact fwProductPow_iff A s k N u b
  rw [hpow,and_comm]
  apply and_congr_right
  intro _
  change (∃ z : fieldSource L ⟶ Z, z ≫ j = e u) ↔
    (e u).left (⊥ : PrimeSpectrum L) ∈ W
  constructor
  · rintro ⟨z,hz⟩
    exact (support _).mpr ⟨z,hz,fun y hy => (cancel_mono j).mp (hy.trans hz.symm)⟩
  · exact fun h => ((support _).mp h).exists
end Q484.Local
