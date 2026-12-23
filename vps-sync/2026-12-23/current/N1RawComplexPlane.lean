import N50_Plane
import N51
import Q484.Perimeter.FlatLaw
import Q484.Spectral.SubsetDiagonal

namespace Q484.Perimeter
open Q484.Spectral Q484.Tensor Q484.OneEquation
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000

def n1RawCoords (z : ℂ) : ℝ × ℝ := (z.re,z.im)
def n1RawMap (x : ℝ × ℝ) : ℂ := x.1 + x.2 * Complex.I
def n1RawPrice (V : Set ℂ) := δ (n1RawCoords '' V)
def n1RawCost (raw : ProbeGlobalCost) (S : Type) [Fintype S] (p : S → ℂ)
    (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ) :=
  raw S (fun i => n1RawCoords (p i)) D V

private theorem n1RawDist (a b : ℂ) :
    dist a b = cartesianLength (n1RawCoords a) (n1RawCoords b) := by
  rw [dist_eq_norm, Complex.norm_def, Complex.normSq_apply, cartesianLength]
  simp only [n1RawCoords, Complex.sub_re, Complex.sub_im, sq]

private theorem n1RawInj : Function.Injective n1RawCoords := by
  intro a b h
  exact Complex.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

private def n1Flat (raw : ProbeGlobalCost) (hr : (probeEuclideanTarget raw).ordinary) :
    FlatCost δ where
  cost := raw
  normal := (probeFlatCost ordinary_flat_law raw hr).normal
  binary := ordinary_flat_law raw hr
  singleton := (probeFlatCost ordinary_flat_law raw hr).singleton

structure N1RawPlaneData (raw : ProbeGlobalCost) : Prop where
  iso : ∀ a b, dist (n1RawMap a) (n1RawMap b) = cartesianLength a b
  full : ∀ (S : Type) [Fintype S] [Nonempty S] (p : S → ℂ), Function.Injective p →
      (n1RawCost raw) S p (fun i => i ∈ (Set.univ : Set S) → Fin 2)
        (Scalar.fullDiagonal Set.univ (Fin 2)) = n1RawPrice (Set.range p)
  insertTrivial : ∀ (S : Type) [Fintype S] (p : S → ℂ), Function.Injective p →
      ∀ I : Set S, I.Nonempty → (n1RawCost raw) S p (fun i => i ∈ I → Fin 2)
        (Scalar.fullDiagonal I (Fin 2)) =
        (n1RawCost raw) I (fun i : I => p i.val) (fun i => i ∈ (Set.univ : Set I) → Fin 2)
          (Scalar.fullDiagonal Set.univ (Fin 2))
  wire : ∀ a b : ℂ, a ≠ b →
      (n1RawCost raw) (Fin 2) ![a,b] (fun i => i ∈ (Set.univ : Set (Fin 2)) → Fin 2)
        (Scalar.fullDiagonal Set.univ (Fin 2)) = dist a b
  collapse : ∀ (S : Type) [Fintype S] [Subsingleton S] (p : S → ℂ)
      (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ), V ≠ 0 → (n1RawCost raw) S p D V = 0
  systems : ∀ (S : Type) [Fintype S] (p : S → ℂ), Function.Injective p →
      (∃ i j, 0 < dist (p i) (p j)) →
      ∃ t : ℝ, 0 < t ∧ ∃ Q : Scalar.OrdinarySystem ℂ S,
        Q.value (fun i => i ∈ (Set.univ : Set S) → Fin 2) (Scalar.fullDiagonal Set.univ (Fin 2)) = 2 ∧
        ∀ (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ), V ≠ 0 →
          (n1RawCost raw) S p D V = t * (Real.log (Q.value D V) / Real.log 2)
  perimeter :
    ∀ V : Set (ℝ × ℝ), V.Finite → V.Nonempty →
      (n1RawMap '' V).Finite ∧ (n1RawMap '' V).Nonempty ∧
      n1RawPrice (n1RawMap '' V) = (∫ θ in (0 : ℝ)..Real.pi, width (convexHull ℝ V) θ) / 2 ∧
      (∃ (p : ℕ → ℝ × ℝ) (n : ℕ), boundaryOrder51 p n ∧
        boundarySites51 p n ⊆ V ∧ convexHull ℝ (boundarySites51 p n) = convexHull ℝ V ∧
        n1RawPrice (n1RawMap '' V) = closedSum51 cartesianLength p n / 2) ∧
      (∀ (r : ℕ → ℝ × ℝ) (m : ℕ), boundaryOrder51 r m →
        convexHull ℝ (boundarySites51 r m) = convexHull ℝ V →
        n1RawPrice (n1RawMap '' V) = closedSum51 cartesianLength r m / 2) ∧
      (∀ a b : ℝ × ℝ, convexHull ℝ V = convexHull ℝ ({a,b} : Set (ℝ × ℝ)) →
        n1RawPrice (n1RawMap '' V) = dist (n1RawMap a) (n1RawMap b)) ∧
      (∀ a : ℝ × ℝ, V = {a} → n1RawPrice (n1RawMap '' V) = 0)

theorem n1_raw_complex_plane (extension : atg33Placement25)
    (comparison : atg34Comparison25) (boundary : ATG58Boundary71Plane25)
    (flat : atgComplexFlat25) :
    fixedTerminalFlux ordinaryTargets ∧
      ∃ raw : ProbeGlobalCost, (probeEuclideanTarget raw).ordinary ∧ N1RawPlaneData raw := by
  obtain ⟨_,_,_,flux,⟨raw,hr⟩,_⟩ := n50_plane extension comparison boundary flat
  let F := n1Flat raw hr
  have pair := flatPair F hr
  have round (x : ℝ × ℝ) : n1RawCoords (n1RawMap x) = x := by
    ext <;> simp [n1RawCoords,n1RawMap]

  have iso : ∀ a b, dist (n1RawMap a) (n1RawMap b) = cartesianLength a b := by
    intro a b
    rw [n1RawDist,round,round]
  have full : ∀ (S : Type) [Fintype S] [Nonempty S] (p : S → ℂ), Function.Injective p →
      (n1RawCost raw) S p (fun i => i ∈ (Set.univ : Set S) → Fin 2)
        (Scalar.fullDiagonal Set.univ (Fin 2)) = n1RawPrice (Set.range p) := by
    intro S _ _ p hp
    let x := fun i => n1RawCoords (p i)
    have hx : Function.Injective x := n1RawInj.comp hp
    have eq : Set.range x = n1RawCoords '' Set.range p := by
      ext z
      constructor
      · rintro ⟨i,rfl⟩
        exact ⟨p i,⟨i,rfl⟩,rfl⟩
      · rintro ⟨_,⟨i,rfl⟩,rfl⟩
        exact ⟨i,rfl⟩
    have h := F.globalDiagonal x hx (Fin 2)
    rw [Fintype.card_fin,Nat.cast_ofNat,div_self (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne',
      mul_one,eq] at h
    exact h
  have insertTrivial : ∀ (S : Type) [Fintype S] (p : S → ℂ), Function.Injective p →
      ∀ I : Set S, I.Nonempty → (n1RawCost raw) S p (fun i => i ∈ I → Fin 2)
        (Scalar.fullDiagonal I (Fin 2)) =
        (n1RawCost raw) I (fun i : I => p i.val) (fun i => i ∈ (Set.univ : Set I) → Fin 2)
          (Scalar.fullDiagonal Set.univ (Fin 2)) := by
    intro S _ p hp I hI
    let x := fun i => n1RawCoords (p i)
    have hx : Function.Injective x := n1RawInj.comp hp
    letI : Nonempty ↥I := hI.to_subtype
    change F.cost S x (fun i => i ∈ I → Fin 2) (fullDiagonal I (Fin 2)) =
      F.cost ↥I (fun i => x i.val) (fun i => i ∈ (Set.univ : Set ↥I) → Fin 2)
        (fullDiagonal Set.univ (Fin 2))
    rcases subsingleton_or_nontrivial S with h | h
    · letI := h
      rw [F.singleton S x _ _ (fullDiagonal_ne_zero _ _),
        F.singleton ↥I _ _ _ (fullDiagonal_ne_zero _ _)]
    · letI := h
      obtain ⟨Q,t,n⟩ := F.normal S x hx
      rw [n.value _ _ (fullDiagonal_ne_zero _ _),subsetDiagonal]
      exact (n.placed (fun i : ↥I => i.val) (fun i => i ∈ (Set.univ : Set ↥I) → Fin 2)
        (fullDiagonal Set.univ (Fin 2)) (fullDiagonal_ne_zero _ _)).symm
  have wire : ∀ a b : ℂ, a ≠ b →
      (n1RawCost raw) (Fin 2) ![a,b] (fun i => i ∈ (Set.univ : Set (Fin 2)) → Fin 2)
        (Scalar.fullDiagonal Set.univ (Fin 2)) = dist a b := by
    intro a b hab
    have hi : Function.Injective (![a,b] : Fin 2 → ℂ) := by
      intro i j e
      fin_cases i <;> fin_cases j <;> simp [hab,Ne.symm hab] at e ⊢
    have he : Set.range (![a,b] : Fin 2 → ℂ) = {a,b} := by
      ext z
      constructor
      · rintro ⟨i,rfl⟩
        fin_cases i <;> simp
      · intro hz
        rcases Set.mem_insert_iff.mp hz with rfl | hz
        · exact ⟨0,rfl⟩
        · exact ⟨1,(Set.mem_singleton_iff.mp hz).symm⟩
    rw [full _ _ hi,he,n1RawPrice,Set.image_insert_eq,Set.image_singleton,pair,n1RawDist]
  have collapse : ∀ (S : Type) [Fintype S] [Subsingleton S] (p : S → ℂ)
      (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ), V ≠ 0 → (n1RawCost raw) S p D V = 0 := by
    intro S _ _ p D _ V hv
    exact F.singleton S (fun i => n1RawCoords (p i)) D V hv
  have systems : ∀ (S : Type) [Fintype S] (p : S → ℂ), Function.Injective p →
      (∃ i j, 0 < dist (p i) (p j)) →
      ∃ t : ℝ, 0 < t ∧ ∃ Q : Scalar.OrdinarySystem ℂ S,
        Q.value (fun i => i ∈ (Set.univ : Set S) → Fin 2) (Scalar.fullDiagonal Set.univ (Fin 2)) = 2 ∧
        ∀ (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ), V ≠ 0 →
          (n1RawCost raw) S p D V = t * (Real.log (Q.value D V) / Real.log 2) := by
    intro S _ p hp hdist
    obtain ⟨i,j,hij⟩ := hdist
    let x := fun i => n1RawCoords (p i)
    have hx : Function.Injective x := n1RawInj.comp hp
    have ne : p i ≠ p j := dist_pos.mp hij
    letI : Nontrivial S := ⟨i,j,fun e => ne (congrArg p e)⟩
    obtain ⟨Q,t,n⟩ := F.normal S x hx
    have ht : 0 < t := by
      rw [n.selector (F.binary S x hx)]
      exact flatPositive F pair _ (Set.finite_range x)
        ⟨x i,⟨i,rfl⟩,x j,⟨j,rfl⟩,fun e => ne (n1RawInj e)⟩
    let G : Scalar.OrdinarySystem ℂ S := ⟨Q.value,Q.unit,Q.mono,Q.mult⟩
    refine ⟨t,ht,G,?_,?_⟩
    · have h := probe_univ_diagonal_value Q (Fin 2)
      rw [Fintype.card_fin,Nat.cast_ofNat] at h
      exact h
    · intro D _ V hv
      exact n.value D V hv
  exact ⟨flux,raw,hr,iso,full,insertTrivial,wire,collapse,systems,
    n51 n1RawMap iso n1RawPrice (n1RawCost raw) full insertTrivial wire collapse systems⟩

end
end Q484.Perimeter
