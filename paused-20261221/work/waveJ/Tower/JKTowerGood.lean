import SingleTowerWindowMask83

namespace Q484.HeightGrid
open scoped Classical

theorem singleTowerWindowGood {W B G Ξ F : Type} [Fintype G] [Field F]
    (K : W → Type) [∀ v, NormedField (K v)] (σ : ∀ v, F →+* K v)
    (A : Ξ → Matrix (B × G) (B × G) F)
    (D : ∀ v, Ξ → Matrix (B × G) (B × G) (K v))
    (r P : ℝ) (chart : Finset G)
    (valid keep ok : W → G → Prop)
    (recv : ∀ v, ∃ except : Finset G, chart ⊆ except ∧
      except.card * ⌊r⌋₊^40 ≤ Fintype.card G ∧ ∀ y ∉ except, valid v y)
    (hkeep : ∀ v y, y ∉ chart → valid v y → keep v y)
    (hok : ∀ v y, y ∉ chart → valid v y → ok v y)
    (window : ∀ v z (i j : B × G), keep v i.2 → ok v i.2 →
      ‖(A z).map (σ v) i j - D v z i j‖ ≤ (2:ℝ)^(-40*P)) :
    ∃ except : W → Finset G, (∀ v, chart ⊆ except v) ∧
      (∀ v, (except v).card * ⌊r⌋₊^40 ≤ Fintype.card G) ∧
      (let Dstar := fun v z => Matrix.of fun (i j : B × G) =>
        if i.2 ∈ except v then D v z i j else (A z).map (σ v) i j
       (∀ v z (i j : B × G), i.2 ∉ except v → (A z).map (σ v) i j = Dstar v z i j) ∧
       (∀ v z i j, ‖Dstar v z i j - D v z i j‖ ≤ (2:ℝ)^(-40*P))) := by
  obtain ⟨except, sub, count, bound⟩ :=
    singleTowerWindowMask83 (B := B) (Ξ := Ξ) (L := Ξ × B × (B × G))
      r chart valid keep ok recv hkeep hok (fun z i j => (z, i.1, j))
      (fun v l y => ‖(A l.1).map (σ v) (l.2.1, y) l.2.2 -
        D v l.1 (l.2.1, y) l.2.2‖) P
      (fun v l y => window v l.1 (l.2.1, y) l.2.2)
  refine ⟨except, sub, count, ?_⟩
  intro Dstar
  constructor
  · intro v z i j hi
    simp [Dstar, hi]
  · intro v z i j
    by_cases hi : i.2 ∈ except v
    · simp only [Dstar, Matrix.of_apply, if_pos hi, sub_self, norm_zero]
      positivity
    · simp only [Dstar, Matrix.of_apply, if_neg hi]
      exact bound v z i j hi

#print axioms singleTowerWindowGood
end Q484.HeightGrid
