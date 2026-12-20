import Q484.MixedSlots.FirstPeriodReductionFamily
import Q484.MixedSlots.FirstPeriodVeluKill

namespace Q484.MixedSlots
open Q484.Crystal Q484.CrystalFull Q484.Height IsLocalRing Q484.Crystal.NeroFirstCopy

theorem firstPeriodMarkedFamily {I K : Type} [Field K] [IsAlgClosed K] [DecidableEq K]
    (B : ValuationSubring K) [DecidableEq (ResidueField B)] [CharP (ResidueField B) 3]
    {R : Type} (src : I → R) (dst : I × Fin 4 → R)
    (W : R → WeierstrassCurve B) (E : R → WeierstrassCurve K) [∀ i, (E i).IsElliptic]
    (D : R → WeierstrassCurve (ResidueField B)) [∀ i, (D i).IsElliptic]
    (he : ∀ i, (W i).map B.toSubring.subtype = E i) (hd : ∀ i, (W i).map (residue B) = D i)
    (countE : TraceTorsionCount.{0} (ringChar K)) (countD : TraceTorsionCount.{0} 3)
    {A G : R → Type} {C : Type} [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (G i)]
    [AddCommGroup C] (a : ∀ i, A i ≃+ (E i).toAffine.Point) (b : ∀ i, (D i).toAffine.Point ≃+ C)
    (ι : ∀ i, A i →+ G i) (inj : ∀ i, Function.Injective (ι i))
    (u : ∀ l : I × Fin 4, A (src l.1) →+ A (dst l))
    (vc : ∀ l : I × Fin 4, G (src l.1) →+ G (dst l))
    (compat : ∀ l x, ι (dst l) (u l x) = vc l (ι (src l.1) x))
    (dual : ∀ l : I × Fin 4, G (dst l) →+ G (src l.1))
    (degree : ∀ l x, dual l (vc l x) = firstDenominator l.2 ^ 2 • x)
    (β : Fin 4 → C →+ C)
    (mark : ∀ r : ∀ i, (E i).toAffine.Point →+ (D i).toAffine.Point,
      (∀ i, TracePointResidue (B := ↥B) B.toSubring.subtype (residue B) (E i) (D i) (r i)) →
      ∀ l x, b (dst l) (r (dst l) (a (dst l) (u l x))) =
        β l.2 (b (src l.1) (r (src l.1) (a (src l.1) x)))) :
    ∃ res : ∀ i, A (src i) →+ C,
      (∀ i, ∃ e : killedBy 4900 (A (src i)) ≃+ killedBy 4900 C, ∀ x, (e x).val = res i x.val) ∧
      ∀ l x, x ∈ (u l).ker ↔ 4900 • x = 0 ∧ β l.2 (res l.1 x) = 0 := by
  obtain ⟨r,hr,s,hs,good⟩ := firstPeriodReductionFamily B W E D he hd countE countD a b
  refine ⟨fun i => s (src i),fun i => good (src i),?_⟩
  intro l
  exact firstPeriodKernelKilled l.2 (u l) (s (src l.1)) (s (dst l)) (β l.2)
    (firstPeriodVeluKill l.2 _ (inj (src l.1)) _ (u l) (vc l) (dual l) (compat l) (degree l))
    (fun x => by rw [hs,hs]; exact mark r hr l x) (good (dst l))

#print axioms firstPeriodMarkedFamily
end Q484.MixedSlots
