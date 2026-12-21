import Q484.Eight3.PhysicalFrame

namespace Q484.Signed
open Q484.HeightGrid Q484.Height Q484.Crystal Q484.Mixed Q484.Rank
open scoped Classical
local instance cmFinitePhysicalPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

set_option maxHeartbeats 8000000 in
theorem cm_physical_finite_marks {I : Type} {ι : I → Type}
    [∀ i, Fintype (ι i)]
    [∀ s : Finset I, LinearOrder (Σ i : ↥s, ι i.val)]
    [∀ s : Finset I, Fintype (Col (Σ i : ↥s, ι i.val) (PairIndex (Σ i : ↥s, ι i.val)))]
    [∀ s : Finset I, DecidableEq (Col (Σ i : ↥s, ι i.val) (PairIndex (Σ i : ↥s, ι i.val)))]
    (W : I → WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    (K : Type) [NontriviallyNormedField K] [NormedAlgebra ℚ_[p.val] K] [CharZero K]
    [IsUltrametricDist K] [CompleteSpace K] [DecidableEq K] [IsAlgClosed K]
    (F : Subfield K) [IsAlgClosed F] [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F K]
    (E' : WeierstrassCurve K) [E'.IsElliptic]
    [∀ i q, TopologicalSpace (bernardiFibre (W i) q)]
    (D : ∀ i, SigmaBernardiData (W i) p K F E')
    (g : Kˣ →* Multiplicative K) (hg : NormalizedLog p.val (RingHom.id K) g)
    (ha' : E'.a₂ ∈ F) (h1' : E'.a₁ = 0) (h3' : E'.a₃ = 0)
    (v : ∀ i, ι i → ((W i).map (Int.castRingHom ℚ)).Point)
    (hP : LinearIndependent ℚ (fun a : Σ i, ι i => rationalTensor E'.toAffine.Point
      ((D a.1).isog.φ (bernardiShortPoint (W a.1) (D a.1).hW K (v a.1 a.2)))))
    (H : ∀ i, Sym2 (ι i) → K)
    (hH : ∀ i a c, H i s(a,c) = heightPolar ((D i).result g hg ha' h1' h3').height (v i a) (v i c)) :
    let R := fun i => (D i).result g hg ha' h1' h3'
    ∃ frame : ∀ s : Finset I, ((Σ i : ↥s, ι i.val) → K) → MarkIndex (Σ i : ↥s, ι i.val) (PairIndex (Σ i : ↥s, ι i.val)) → K,
      (∀ s : Finset I, IsPhysicalCMFrame (fun i : ↥s => W i.val) p K F E'
        (fun i => D i.val) g hg ha' h1' h3' (fun i => v i.val) (frame s)) ∧
      ((∀ s : Finset I, ∃ chi U, HasMarkedGrids U (frame s chi)) →
        ∀ s : Finset I, AlgebraicIndependent F
          (fun a : Σ i : ↥s, ι i.val ⊕ Sym2 (ι i.val) =>
            Sum.elim ((R a.1.val).q ∘ v a.1.val) (H a.1.val) a.2)) := by
  intro R
  have each := fun (s : Finset I) =>
    let f : (Σ i : ↥s, ι i.val) → (Σ i, ι i) := fun a => ⟨a.1.val,a.2⟩
    have hf : Function.Injective f := by
      rintro ⟨⟨i,hi⟩,a⟩ ⟨⟨j,hj⟩,b⟩ e
      change (⟨i,a⟩ : Σ i, ι i) = ⟨j,b⟩ at e
      cases e
      rfl
    cm_physical_frame (ι := fun i : ↥s => ι i.val) (fun i => W i.val) p K F E'
      (fun i => D i.val) g hg ha' h1' h3' (fun i => v i.val) (hP.comp f hf)
      (fun i => H i.val) (fun i => hH i.val)
  choose frame desc finish using each
  refine ⟨frame,desc,?_⟩
  intro grids s
  obtain ⟨chi,U,levels⟩ := grids s
  exact finish s chi U levels

end Q484.Signed
