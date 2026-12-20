import Q484.Spectral.PositiveRepeatedN6

namespace Q484.Spectral
open Real
open scoped Classical
noncomputable section

/-- ATG §3.2 at positive diameter. The zero tensor has a separate
sentinel in ImageTarget. Grouping is stated directly at the level
of the cost, before choosing a character on the larger placement. -/
structure InjectivePlacementN6 (T : ImageTarget) : Prop where
  nonneg : ∀ x y, 0 ≤ T.dist x y
  self : ∀ x, T.dist x x = 0
  zero : ∀ (S : Type) [Fintype S] (x : S → T.Y)
    (D : S → Type) [∀ i, Fintype (D i)], T.cost S x D 0 = 0
  collapse : ∀ (S : Type) [Fintype S] (y : T.Y)
    (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ),
    V ≠ 0 → T.cost S (fun _ => y) D V = 0
  transport : ∀ (S : Type) [Fintype S] (x y : S → T.Y)
    (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ), V ≠ 0 →
    T.cost S y D V ≤ T.cost S x D V +
      ∑ i, T.dist (x i) (y i) * (log (Fintype.card (D i)) / log 2)
  positive : ∀ (S : Type) [Fintype S] [Nontrivial S] (x : S → T.Y),
    Function.Injective x → (∃ i j, 0 < T.dist (x i) (x j)) →
    ∃ (Q : OrdinarySystem S) (t : ℝ), 0 < t ∧
      ∀ (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ), V ≠ 0 →
        T.cost S x D V = t * (log (Q.value D V) / log 2)
  group : ∀ (S : Type) [Fintype S] [Nontrivial S] (x : S → T.Y)
    (I : Type) [Fintype I] (e : I → S) (D : I → Type)
    [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ), V ≠ 0 →
    T.cost I (x ∘ e) D V = T.cost S x (incidenceBasis e D) (incidenceTensor e D V)
  wire : ∀ {r : ℕ} (x : Fin r → T.Y) (i j : Fin r), i ≠ j →
    T.cost (Fin r) x (fun u => u ∈ ({i,j} : Finset (Fin r)) → ZMod 2)
      (fullDiagonal (({i,j} : Finset (Fin r)) : Set (Fin r)) (ZMod 2)) = T.dist (x i) (x j)

theorem InjectivePlacementN6.full {T : ImageTarget} (d : InjectivePlacementN6 T) :
    PositivePlacementData T :=
  ⟨d.nonneg, d.self, d.zero, d.collapse, d.transport,
    fun I _ _ x => positiveRepeatedN6 T d.self d.positive d.group I x, d.group, d.wire⟩

#print axioms InjectivePlacementN6.full
end
end Q484.Spectral
