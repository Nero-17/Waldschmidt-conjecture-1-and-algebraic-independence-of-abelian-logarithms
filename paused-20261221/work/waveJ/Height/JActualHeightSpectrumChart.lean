import JActualHeightSpecialChart
namespace Q484.Crystal
open MvPolynomial IsLocalRing
variable {R L J K : Type*} [CommRing R] [IsLocalRing R] [Field L]

theorem actualSpecialOpen {T k : Type*} [CommRing T] [Field k]
    (f : T →+* k) (w : T) (d : J → T)
    (hcover : PrimeSpectrum.zeroLocus ({w} : Set T) ⊆
      ⋃ j, (PrimeSpectrum.basicOpen (d j) : Set (PrimeSpectrum T)))
    (hw : f w = 0) : ∃ j, f (d j) ≠ 0 := by
  have prime : (RingHom.ker f).IsPrime := by
    constructor
    · intro eq
      have one : (1:T) ∈ RingHom.ker f := by rw [eq]; simp
      exact one_ne_zero ((map_one f).symm.trans (RingHom.mem_ker.mp one))
    · intro a b hab
      rw [RingHom.mem_ker, map_mul, mul_eq_zero] at hab
      exact hab.imp RingHom.mem_ker.mpr RingHom.mem_ker.mpr
  let z : PrimeSpectrum T := ⟨RingHom.ker f, prime⟩
  have hz : z ∈ PrimeSpectrum.zeroLocus ({w} : Set T) := by
    change ({w} : Set T) ⊆ ↑(RingHom.ker f)
    exact Set.singleton_subset_iff.mpr (RingHom.mem_ker.mpr hw)
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (hcover hz)
  change d j ∉ RingHom.ker f at hj
  exact ⟨j,fun h => hj (RingHom.mem_ker.mpr h)⟩

theorem actualSpectrumChartReduction (ι : R →+* L) (inj : Function.Injective ι)
    (I : Ideal R) (x : Bool → R)
    (U : J → Bool → MvPolynomial Bool R) (V : K → Bool → MvPolynomial Bool R)
    (w : MvPolynomial Bool (ResidueField R)) (hw : eval (residue R ∘ x) w = 0)
    (hu : PrimeSpectrum.zeroLocus {w} ⊆ ⋃ j, (PrimeSpectrum.basicOpen
      (MvPolynomial.map (residue R) (U j true)) : Set (PrimeSpectrum _)))
    (hv : PrimeSpectrum.zeroLocus {w} ⊆ ⋃ k, (PrimeSpectrum.basicOpen
      (MvPolynomial.map (residue R) (V k true)) : Set (PrimeSpectrum _)))
    (cross : ∀ j k, ι (eval x (U j false)) * ι (eval x (V k true)) =
      ι (eval x (V k false)) * ι (eval x (U j true))) :
    ∃ j k, ∀ m : ℕ, let f := Ideal.Quotient.mk (I ^ m)
      ∃ (hb : IsUnit (f (eval x (U j true)))) (hd : IsUnit (f (eval x (V k true)))),
        f (eval x (U j false)) * ↑(hb.unit⁻¹) =
        f (eval x (V k false)) * ↑(hd.unit⁻¹) := by
  exact actualSpecialChartReduction ι inj I x U V
    (actualSpecialOpen (eval (residue R ∘ x)) w (fun j => MvPolynomial.map (residue R) (U j true)) hu hw)
    (actualSpecialOpen (eval (residue R ∘ x)) w (fun k => MvPolynomial.map (residue R) (V k true)) hv hw)
    cross
end Q484.Crystal

