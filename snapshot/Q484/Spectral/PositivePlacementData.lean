import Q484.Spectral.UnitTerminalFlux

namespace Q484.Spectral
open Real
open scoped Classical
noncomputable section

/-- ATG §3.2 at positive diameter. The zero tensor has a separate
sentinel in ImageTarget. Grouping is stated directly at the level
of the cost, before choosing a character on the larger placement. -/
structure PositivePlacementData (T : ImageTarget) : Prop where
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
    (∃ i j, 0 < T.dist (x i) (x j)) →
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

theorem PositivePlacementData.ordinary {T : ImageTarget} (data : PositivePlacementData T)
    (systems : ∀ (S : Type) [Fintype S] [Nontrivial S], Nonempty (OrdinarySystem S)) :
    T.ordinary := by
  refine ⟨data.nonneg, data.self, data.zero, data.collapse, data.transport, ?_, data.wire⟩
  intro S _ _ x
  have spectral : ∃ (Q : OrdinarySystem S) (t : ℝ), 0 ≤ t ∧
      ∀ (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ), V ≠ 0 →
        T.cost S x D V = t * (log (Q.value D V) / log 2) := by
    by_cases pos : ∃ i j, 0 < T.dist (x i) (x j)
    · obtain ⟨Q,t,ht,h⟩ := data.positive S x pos
      exact ⟨Q,t,ht.le,h⟩
    obtain ⟨Q⟩ := systems S
    obtain ⟨i⟩ := (inferInstance : Nonempty S)
    have z (a b : S) : T.dist (x a) (x b) = 0 :=
      le_antisymm (not_lt.mp (fun h => pos ⟨a,b,h⟩)) (data.nonneg _ _)
    refine ⟨Q,0,le_rfl,?_⟩
    intro D _ V hV
    have hu := data.transport S (fun _ => x i) x D V hV
    have hl := data.transport S x (fun _ => x i) D V hV
    simp only [data.collapse S (x i) D V hV, z, zero_mul, Finset.sum_const_zero, add_zero] at hu hl
    rw [zero_mul]
    exact le_antisymm hu hl
  obtain ⟨Q,t,ht,h⟩ := spectral
  refine ⟨Q,t,ht,h,?_⟩
  intro I _ e D _ V hV
  rw [data.group S x I e D V hV]
  apply h
  intro he
  apply hV
  funext v
  exact congrFun he (incidenceEquiv e D v)

/-- One genuine nonconstant placement in the spectral plane supplies
the harmless scale-zero character for every finite nontrivial label set. -/
theorem positivePlacementSystems {T : ImageTarget} (data : PositivePlacementData T)
    (a b : T.Y) (h : 0 < T.dist a b)
    (S : Type) [Fintype S] [Nontrivial S] : Nonempty (OrdinarySystem S) := by
  obtain ⟨i,j,hij⟩ := exists_pair_ne S
  let x : S → T.Y := fun u => if u = i then a else b
  obtain ⟨Q,_⟩ := data.positive S x ⟨i,j,by simpa [x,Ne.symm hij] using h⟩
  exact ⟨Q⟩

#print axioms PositivePlacementData.ordinary
#print axioms positivePlacementSystems
end
end Q484.Spectral
