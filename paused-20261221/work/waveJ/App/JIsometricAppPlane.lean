import Q484.Perimeter.Raw

namespace Q484.Perimeter
open Q484.Spectral Q484.Tensor
open scoped Classical
noncomputable section

variable {𝕜 X : Type} [Field 𝕜]

theorem planeInjection1444 (d : X → X → ℝ) (diag : ∀ x, d x x = 0)
    (f : ℝ × ℝ → X) (iso : ∀ a b, d (f a) (f b) = cartesianLength a b) :
    Function.Injective f := by
  intro a b hab
  have hz : cartesianLength a b = 0 := by rw [← iso a b, hab, diag]
  unfold cartesianLength at hz
  have hs : (a.1 - b.1)^2 + (a.2 - b.2)^2 = 0 := by
    calc
      _ = (Real.sqrt ((a.1 - b.1)^2 + (a.2 - b.2)^2))^2 :=
        (Real.sq_sqrt (by positivity)).symm
      _ = 0 := by rw [hz]; norm_num
  apply Prod.ext
  · nlinarith [sq_nonneg (a.2 - b.2)]
  · nlinarith [sq_nonneg (a.1 - b.1)]

theorem planeRange1444 {S : Type} (f : ℝ × ℝ → X) (p : S → ℝ × ℝ) :
    Set.range (f ∘ p) = f '' Set.range p := by
  ext y
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨p i, ⟨i, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, rfl⟩

theorem isometricPlanePrice1444 [CharZero 𝕜]
    (d : X → X → ℝ) (diag : ∀ x, d x x = 0)
    (f : ℝ × ℝ → X) (iso : ∀ a b, d (f a) (f b) = cartesianLength a b)
    (price : Set X → ℝ) (metric : ∀ a b, price {a,b} = d a b)
    (cost : ∀ (S : Type) [Fintype S] (p : S → X) (D : S → Type)
      [∀ i, Fintype (D i)], ((∀ i, D i) → 𝕜) → ℝ)
    (mono : ∀ (S : Type) [Fintype S] (p : S → X), Function.Injective p →
      ∀ (D E : S → Type) [∀ i, Fintype (D i)] [∀ i, Fintype (E i)]
        (M : ∀ i, Matrix (D i) (E i) 𝕜) (V : (∀ i, E i) → 𝕜),
        V ≠ 0 → Scalar.contractSites M V ≠ 0 →
        cost S p D (Scalar.contractSites M V) ≤ cost S p E V)
    (binary : ∀ (S : Type) [Fintype S] (p : S → X), Function.Injective p →
      ∀ I : Set S, I.Nonempty → cost S p (fun i => i ∈ I → Fin 2)
        (Scalar.fullDiagonal I (Fin 2)) = price (p '' I))
    (normal : ∀ (S : Type) [Fintype S] (p : S → X), Function.Injective p →
      0 < price (Set.range p) → ∃ Q : Scalar.OrdinarySystem 𝕜 S,
      ∀ (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → 𝕜), V ≠ 0 →
        cost S p D V = price (Set.range p) * (Real.log (Q.value D V) / Real.log 2)) :
    (∀ V : Set (ℝ × ℝ), V.Finite → V.Nonempty → price (f '' V) = δ V) ∧
    (∀ (S : Type) [Fintype S] [DecidableEq S] [Nontrivial S]
      (p : S → ℝ × ℝ), Function.Injective p →
      ∀ (I : Set S), I.Nonempty → ∀ (D : Type) [Fintype D] [Nonempty D],
        cost S (f ∘ p) (fun i => i ∈ I → D) (Scalar.fullDiagonal I D) =
          δ (p '' I) * (Real.log (Fintype.card D) / Real.log 2)) := by
  have hf := planeInjection1444 d diag f iso
  let R : Raw 𝕜 (fun t => price (f '' t)) :=
    { cost := by
        intro S inst p D fin V
        exact cost S (f ∘ p) D V
      mono := by
        intro S inst p hp
        exact mono S (f ∘ p) (hf.comp hp)
      binary := by
        intro S inst p hp I hi
        simpa only [Set.image_image, Function.comp_def] using
          binary S (f ∘ p) (hf.comp hp) I hi }
  let G : Scalar.WholePlane 𝕜 (fun t => price (f '' t)) :=
    { atSites := by
        intro S inst p hp ap
        exact (normal S (f ∘ p) (hf.comp hp)
          (by rw [planeRange1444]; exact ap)).choose }
  have rep : R.represents G := by
    intro S inst p hp ap D fin V hV
    have aq : 0 < price (Set.range (f ∘ p)) := by rw [planeRange1444]; exact ap
    have hn := normal S (f ∘ p) (hf.comp hp) aq
    exact (hn.choose_spec D V hV).trans
      (congrArg (fun t => t * (Real.log (hn.choose.value D V) / Real.log 2))
        (congrArg price (planeRange1444 f p)))
  have pair : ∀ a b, price (f '' {a,b}) = cartesianLength a b := by
    intro a b
    rw [Set.image_insert_eq, Set.image_singleton, metric, iso]
  have hper := R.perimeter G rep pair
  refine ⟨hper, ?_⟩
  intro S inst dec nt p hp I hi D fin ne
  obtain ⟨a,b,hab⟩ := exists_pair_ne S
  have ap := R.positive pair (Set.range p) (Set.finite_range p)
    ⟨p a, ⟨a,rfl⟩, p b, ⟨b,rfl⟩, hp.ne hab⟩
  have hn : Scalar.fullDiagonal (𝕜 := 𝕜) I D ≠ 0 := by
    obtain ⟨u⟩ := ne
    intro he
    have hx := congrFun he (fun _ _ => u)
    rw [Scalar.fullDiagonal, ite_eq_left ⟨u, fun _ _ => rfl⟩] at hx
    exact one_ne_zero hx
  exact (rep S p hp ap _ _ hn).trans
    (((G.diagonals_of_bits (R.bits G rep)) S p hp ap I hi D).trans
      (congrArg (fun t : ℝ => t * (Real.log (Fintype.card D) / Real.log 2))
        (hper _ ((Set.toFinite I).image p) (hi.image p))))

end
end Q484.Perimeter
