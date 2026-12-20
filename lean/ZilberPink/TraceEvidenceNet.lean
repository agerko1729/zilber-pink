import ZilberPink.TraceEvidenceCell
import ZilberPink.FirstMonodromyGenerators

/-!
# A finite network of ordinary disks detecting the whole fundamental group
-/

namespace ZilberPink.Fuchsian.Infinitesimal.TraceEvidence

open Filter Function Set Metric PathCover Coordinates DiskFlow Matrix
open scoped Topology Matrix.Norms.Frobenius
noncomputable section
variable {r : ℕ} {P : Finset ℂ} {A B F U : ℂ → Mat r}

structure Net (P : Finset ℂ) (A : ℂ → Mat r) (x : punctured P) where
  S : Set (Path x x)
  generates : Generates S
  finite : S.Finite
  cells : Finset (Cell P A)
  initial : ∃ C ∈ cells, x.val ∈ C.disk
  covers : ∀ γ ∈ S, ∀ t, ∃ C ∈ cells, (γ t).val ∈ C.disk

theorem exists_net (ha : AnalyticOnNhd ℂ A (punctured P)) (x : punctured P) :
    Nonempty (Net P A x) := by
  obtain ⟨S,hs,hg⟩ := exists_generating_loops P x
  let K := {x.val} ∪ ⋃ γ ∈ S, Set.range (Subtype.val ∘ γ)
  have hK : IsCompact K := isCompact_singleton.union (hs.isCompact_biUnion fun γ _ =>
    isCompact_range (continuous_subtype_val.comp γ.continuous))
  have hP : K ⊆ punctured P := union_subset (singleton_subset_iff.mpr x.property)
    (iUnion₂_subset fun γ _ _ ⟨t,ht⟩ => ht ▸ (γ t).property)
  obtain ⟨s,hu⟩ := hK.elim_finite_subcover (fun C : Cell P A => C.disk) (fun _ => isOpen_ball)
    (fun z hz => mem_iUnion.mpr (Cell.exists_through ha (hP hz)))
  have ht (z : ℂ) (hz : z ∈ K) : ∃ C ∈ s, z ∈ C.disk := by simpa using hu hz
  exact ⟨⟨S,hg,hs,s,ht _ (Or.inl rfl),fun γ h t =>
    ht _ (Or.inr (mem_iUnion₂.mpr ⟨γ,h,t,rfl⟩))⟩⟩

namespace Net

variable {x : punctured P} (N : Net P A x)

abbrev Node := {C // C ∈ N.cells}
abbrev Meet := {p : N.Node × N.Node // (p.1.val.disk ∩ p.2.val.disk).Nonempty}

def b (p : N.Meet) : ℂ := (algebraic_mem (isOpen_ball.inter isOpen_ball) p.property).choose

theorem b_spec (p : N.Meet) :
    N.b p ∈ p.val.1.val.disk ∩ p.val.2.val.disk ∧ IsAlgebraic ℚ (N.b p) :=
  (algebraic_mem (isOpen_ball.inter isOpen_ball) p.property).choose_spec

abbrev Edge := N.Meet × Bool
abbrev Vertex := N.Node ⊕ N.Meet

def node (e : N.Edge) : N.Node := if e.2 then e.1.val.1 else e.1.val.2

def source (e : N.Edge) : N.Vertex := .inl (N.node e)
def target (e : N.Edge) : N.Vertex := .inr e.1

def loc : N.Vertex → ℂ := Sum.elim (fun C => C.val.a) N.b

theorem loc_alg (v : N.Vertex) : IsAlgebraic ℚ (N.loc v) := by
  cases v with
  | inl C => exact C.val.alg
  | inr p => exact (N.b_spec p).2

theorem target_mem (e : N.Edge) : N.loc (N.target e) ∈ (N.node e).val.disk := by
  obtain ⟨p,t⟩ := e
  cases t
  · exact (N.b_spec p).1.2
  · exact (N.b_spec p).1.1

end Net
end
end ZilberPink.Fuchsian.Infinitesimal.TraceEvidence
