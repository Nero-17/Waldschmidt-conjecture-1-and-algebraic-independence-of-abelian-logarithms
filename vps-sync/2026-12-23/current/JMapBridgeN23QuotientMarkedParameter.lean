import Q484.CrystalFull.Deuring72Quotient

open CategoryTheory
namespace Q484.Crystal
universe u v
variable {C : Type u} [Category.{v} C] {B X Y K L T : C}

-- N23quot 在核比较完成后调用。实际商、分类映射、取点相容性和次数界
-- 须由原件实例化。N23fixed 取 hz 作 hzero，取最后一项作固定点复合特化。
theorem n23QuotientMarkedParameter
    {W : C} (base : X ⟶ W) [Mono base]
    (π : X ⟶ B) (ρ : Y ⟶ B) (i : K ⟶ X) (j : L ⟶ X)
    (f : X ⟶ Y) (β : X ⟶ X) [Epi f] [Epi β] (OY : B ⟶ Y) (OX : B ⟶ X)
    (fp : f ≫ ρ = π) (bp : β ≫ π = π) (fo : OX ≫ f = OY) (bo : OX ≫ β = OX)
    (h : K ≅ L) (hi : h.hom ≫ j ≫ base = i ≫ base)
    (hf : TraceKillsKernel π i f OY) (hg : TraceKillsKernel π j β OX)
    (uf : TraceKillsKernel π i β OX → ∃ a : Y ⟶ X, f ≫ a = β)
    (ug : TraceKillsKernel π j f OY → ∃ b : X ⟶ Y, β ≫ b = f)
    {ℓ : ℕ} [NeZero ℓ] (basis : LevelPlane ℓ → (T ⟶ X))
    (M : LevelPlane ℓ ≃ₗ[ZMod ℓ] LevelPlane ℓ)
    (act : ∀ x, basis x ≫ β = basis (M x))
    {A k : Type*} [CommRing A] [Field k] (r : A →+* k)
    (φ : PowerSeries A →+* PowerSeries A)
    (classifies : ∀ a : Y ≅ X, a.hom ≫ π = ρ → OY ≫ a.hom = OX →
      (∀ x, (basis (M.symm x) ≫ f) ≫ a.hom = basis x) →
      (r.comp PowerSeries.constantCoeff).comp φ = r.comp PowerSeries.constantCoeff)
    {E D : Type*} [AddCommGroup E] [AddCommGroup D]
    (evalX : (T ⟶ X) → E) (b : LevelPlane ℓ →+ E)
    (basisPt : ∀ x, evalX (basis x) = b x)
    (F : E →+ D) (S : E →+ E) (points : (Y ≅ X) → (D ≃+ E))
    (compose : ∀ a : Y ≅ X, f ≫ a.hom = β → ∀ x, points a (F x) = S x)
    (shift : ∀ t : T ⟶ X, evalX (t ≫ β) = S (evalX t))
    (hl : 5 ≤ ℓ) (inj : Function.Injective b) :
    ∃ a : Y ≅ X, f ≫ a.hom = β ∧ a.hom ≫ π = ρ ∧ OY ≫ a.hom = OX ∧
      (∀ x, (basis (M.symm x) ≫ f) ≫ a.hom = basis x) ∧
      r (PowerSeries.constantCoeff (φ PowerSeries.X)) = 0 ∧
      ∀ (z : D ≃+ E), (∀ x, z (adjustedLevel F b M x) = b x) →
      ∀ (deg : (E →+ E) → ℕ)
    (parallelogram : ∀ u : E ≃+ E, u = (points a).symm.trans z →
      deg (u.toAddMonoidHom + AddMonoidHom.id E) +
      deg (u.toAddMonoidHom - AddMonoidHom.id E) =
      2 * deg u.toAddMonoidHom + 2 * deg (AddMonoidHom.id E))
    (du : deg ((points a).symm.trans z).toAddMonoidHom = 1) (di : deg (AddMonoidHom.id E) = 1)
    (kernel : ∀ g : E →+ E, g = ((points a).symm.trans z).toAddMonoidHom - AddMonoidHom.id E →
      g ≠ 0 → Finite g.ker ∧ Nat.card g.ker ≤ deg g),
      z = points a ∧ ∀ x, z (F x) = S x := by
  obtain ⟨a, ha, hp, ho, hm, hz⟩ :=
    deuring72_kernel_to_parameter base π ρ i j f β OY OX fp bp fo bo h hi hf hg
      uf ug basis M act r φ classifies
  refine ⟨a, ha, hp, ho, hm, hz, ?_⟩
  intro z mark deg para du di ker
  have compat : ∀ x, S (b x) = b (M x) := by
    intro x
    rw [← basisPt x, ← shift, act, basisPt]
  exact fullLevel_identification hl b inj M F S (points a) z (compose a ha)
    compat mark deg para du di ker

end Q484.Crystal
