import Q484.HeightFull.RankArchGroundAvoid
namespace Q484.Height
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.HeightFull ComplexFactor
open scoped CategoryTheory.MonObj Classical
variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {G B T U : Over (Spec (.of K))} [GrpObj G] [IsCommMonObj G] [GrpObj B] [IsCommMonObj B]
    [GrpObj T] [IsCommMonObj T]
    {I H : Type} [LinearOrder I] [Fintype I] [AddCommGroup H]
local notation "O" => Over.mk (𝟙 (Spec (CommRingCat.of K)))
local notation "F" => Over.mk (fieldSpecMap K L)

theorem rankStopSectionCenterChart (R : schemePoints G O) (b : I → (G ⟶ B)) [∀ i, IsMonHom (b i)]
    (φ₀ : schemePoints B O →+ H) {points : I → H} (ind : LinearIndependent ℤ points)
    {P : ∀ i : I, upperMarks i → schemePoints B O}
    (labels : ∀ i j, φ₀ (P i j) = points j.val)
    (base : ∀ i, φ₀ (markedGroundMap (b i) R) = points i)
    (n : ℕ) (hn : 2 ≤ n) (i : I) (j : upperMarks i)
    (op : U ⟶ B) [Mono op] (v : O ⟶ U) (hv : v ≫ op = (n • R).toMul ≫ b i)
    (s : U ⟶ T) (sec : schemePoints B F → schemePoints T F)
    (chart : ∀ a, a ≠ 0 → a ≠ restrictPoints B (fieldPointArrow K L) (P i j) →
      a ≠ -restrictPoints B (fieldPointArrow K L) (P i j) →
      ∃ w : F ⟶ U, w ≫ op = a.toMul ∧ w ≫ s = (sec a).toMul) :
    ∃ a, (sec a).toMul = (fieldPointArrow K L ≫ v) ≫ s := by
  let a : schemePoints B O := Additive.ofMul ((n • R).toMul ≫ b i)
  have h := markedGroundUnitGood R b φ₀ ind labels base n hn i
  have inj := fieldPoints_injective K L B
  obtain ⟨w,hw,hs⟩ := chart (restrictPoints B (fieldPointArrow K L) a)
    (fun e => h.1 (inj (e.trans (map_zero _).symm))) (fun e => (h.2 j).1 (inj e))
    (fun e => (h.2 j).2 (inj (e.trans (map_neg _ _).symm)))
  have eq : w = fieldPointArrow K L ≫ v := by
    apply (cancel_mono op).mp
    rw [hw,Category.assoc,hv]
    rfl
  exact ⟨_,hs.symm.trans (congrArg (fun x => x ≫ s) eq)⟩
#print axioms rankStopSectionCenterChart
end Q484.Height
