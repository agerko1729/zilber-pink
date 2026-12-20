import ZilberPink.CodimensionTestPiece
import ZilberPink.ShortPowerInput

/-!
# Small inputs and optimal members of small codimension

Both bounds concern one fixed variation. An irreducible
input can have singularities. The codimension inequality
uses its source dimension.
-/

namespace ZilberPink.Coordinates.CodimensionTest

open Set TopologicalSpace ShortPower
noncomputable section
variable {A : ModelObj} {r d : ℕ} (V : Variation A.M r)

def Bounds (d : ℕ) : Prop := ∀ Y, Bound V d Y

def members (d : ℕ) (Y : Subvariety A.X) : Set (Subvariety A.X) :=
  {Z ∈ optima V.data.e (inside (Y : Set A.X)) | sdim Y ≤ sdim Z + d}

def FiniteOptima (d : ℕ) : Prop := ∀ Y, (members V d Y).Finite

private theorem wf (A : ModelObj) : WellFounded ((· < ·) : Subvariety A.X → Subvariety A.X → Prop) := by
  letI := A.M.noetherian
  letI : WellFoundedLT (Subvariety A.X) :=
    StrictMono.wellFoundedLT (f:=fun Y : Subvariety A.X => (⟨Y,Y.isClosed⟩ : Closeds A.X)) (fun _ _ h => h)
  exact wellFounded_lt

variable {V}

theorem bounds_of_inputs (h : ShortPower.Inputs d V) : Bounds V d := by
  intro Y
  induction Y using (wf A).induction with
  | h Y ih =>
    by_cases hd : sdim Y ≤ d
    · obtain ⟨D,hD,hn,he⟩ := Variation.boundsDrops_of_finite (h Y hd)
      exact ⟨D,hD,hn.not_ge,fun Z hZ _ hh => he Z hZ hh⟩
    obtain ⟨P,j,hj⟩ := affine_piece A Y
    apply extend_bound P V
    apply whole_bound (V.pullback P.regular) (fun i => chartCoord P.B i j) (regular_coord hj) (chart_separates hj)
      (by rw [P.dimension_of_whole];omega)
    intro C hC
    apply restrict_bound P V C
    apply ih
    rw [P.dimension_of_whole,←dim_piece P C] at hC
    apply lt_of_le_of_ne _ (fun he => hC.ne (congrArg sdim he))
    change closure (P.val '' (C : Set P.B.X)) ⊆ (Y : Set A.X)
    rw [←P.closure_range]
    exact closure_mono (image_subset_range _ _)

theorem Bounds.finite (h : Bounds V d) : FiniteOptima V d := by
  letI := A.M.noetherian
  intro Y
  induction Y using (wf A).induction with
  | h Y ih =>
    obtain ⟨D,hD,hn,he⟩ := h Y
    let T := maximalMembers (inside ((Y : Set A.X) ∩ D))
    have ht : T.Finite := finite_maximalMembers_inside (Y.isClosed.inter hD)
    have hlt (W) (hw : W ∈ T) : W < Y := lt_of_le_of_ne (hw.1.trans inter_subset_left)
      (fun e => hn (e ▸ hw.1.trans inter_subset_right))
    refine ((ht.biUnion (fun W hw => ih W (hlt W hw))).insert Y).subset ?_
    rintro Z ⟨hz,hd⟩
    by_cases hh : Z = Y
    · exact .inl hh
    have hl : Z < Y := lt_of_le_of_ne hz.1 hh
    have hm := he Z hl.le hd (hz.2 Y Subset.rfl hl)
    obtain ⟨W,hW,hw⟩ := exists_maximal_inside (Y.isClosed.inter hD)
      (show Z ∈ inside ((Y : Set A.X) ∩ D) from subset_inter hl.le hm)
    have hu := sdim_strictMono A.smooth.1 (hlt _ hW)
    exact .inr (mem_iUnion₂.mpr ⟨W,hW,optimal_restrict hz hw (hlt _ hW).le,hu.le.trans hd⟩)

theorem FiniteOptima.inputs (h : FiniteOptima V d) : ShortPower.Inputs d V := by
  intro Y hd
  refine (h Y).subset fun Z hz => ⟨hz,?_⟩
  have hZ : 0 ≤ sdim Z := Int.natCast_nonneg _
  omega

theorem inputs_iff_bounds : ShortPower.Inputs d V ↔ Bounds V d :=
  ⟨bounds_of_inputs,fun h => h.finite.inputs⟩

theorem inputs_iff_finite : ShortPower.Inputs d V ↔ FiniteOptima V d :=
  ⟨fun h => (bounds_of_inputs h).finite,FiniteOptima.inputs⟩

theorem FiniteOptima.pullback {B : ModelObj} (h : FiniteOptima V d) {f : B.X → A.X}
    (hf : B.M.RegularInCharts A.M f) : FiniteOptima (V.pullback hf) d := by
  apply inputs_iff_finite.mp
  intro Y hd
  have ht (Z : Subvariety B.X) (hz : Z ≤ Y) : sdim (hf.imageClosure Z) ≤ d :=
    (hf.sdim_imageClosure_le Z).trans (((sdim_strictMono B.smooth.1).monotone hz).trans hd)
  exact (hf.pullback_induction V A.smooth (Allowed:=fun T => T ⊆ (Y : Set B.X))
    (P:=fun _ => True) (Q:=fun _ => True) (fun _ _ ha _ hy => Subset.trans hy.1 ha)
    (fun Z hZ => ⟨hf.exceptional_lt Z,(hf.exceptional_le Z).trans hZ⟩)
    (fun Z hZ => ⟨h.inputs _ (ht Z hZ),fun _ _ => trivial⟩)
    (fun _ _ _ _ _ _ => trivial) Y.isClosed Subset.rfl).1

end
end ZilberPink.Coordinates.CodimensionTest
