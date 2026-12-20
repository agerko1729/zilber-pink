import ZilberPink.RatioLogCell

/-!
# An integral recurrence for a pair of elliptic trajectories
-/

namespace ZilberPink.Schneider

open Filter Set RatioLog
open scoped Topology
noncomputable section

variable {K E : Type} [Field K] [Field E]

def increment (a h d : K) (i j : ℕ) (u v w : K) :=
  d*((i:K)*a*u+j*(6*v+h*w))

def flow (a h d b x y v w : K) : ℕ → ℕ → ℕ → ℕ → ℕ → K
  | 0, i,j,k,l => x^i*y^j*(v^k*w^l)
  | r+1, i,j,k,l =>
    let t := flow a h d b x y v w r
    increment a h d i j (t (i-1) (j+1) k l) (t (i+2) (j-1) k l) (t i (j-1) k l) +
    increment a h b k l (t i j (k-1) (l+1)) (t i j (k+2) (l-1)) (t i j k (l-1))

theorem map_flow (σ : K →+* E) (a h d b x y v w : K) (r i j k l : ℕ) :
    σ (flow a h d b x y v w r i j k l) =
    flow (σ a) (σ h) (σ d) (σ b) (σ x) (σ y) (σ v) (σ w) r i j k l := by
  induction r generalizing i j k l with
  | zero => simp only [flow,map_mul,map_pow]
  | succ r ih => simp only [flow,increment,map_add,map_mul,map_natCast,map_ofNat,ih]

variable {m N : ℕ} {a h d b x y v w : K}

private theorem increment_bound (ha : Sized a m) (hh : Sized h m) (hd : Sized d m)
    {i j p : ℕ} (hi : i ≤ 2^m) (hj : j ≤ 2^m) (h₆ : 6 ≤ 2^m)
    (hx : Sized x p) (hy : Sized y p) (hv : Sized v p) :
    Sized (increment a h d i j x y v) (p+3*m+2) := by
  have hs := (((Sized.nat hi).mul ha).mul hx).mono (show m+m+p ≤ m+(m+p+1) by omega)
  have ht : Sized (6:K) m := by simpa using (Sized.nat (K:=K) h₆)
  have hu := (Sized.nat hj).mul ((ht.mul hy).add (hh.mul hv))
  exact (hd.mul (hs.add hu)).mono (by omega)

theorem flow_bound (ha : Sized a m) (hh : Sized h m) (hd : Sized d m) (hb : Sized b m)
    (hx : Sized x m) (hy : Sized y m) (hv : Sized v m) (hw : Sized w m) (hN : N+6 ≤ 2^m)
    {r i j k l : ℕ} (hn : i+j+k+l+2*r ≤ N) :
    Sized (flow a h d b x y v w r i j k l) (m*N+(3*m+3)*r) := by
  induction r generalizing i j k l with
  | zero =>
    refine (((hx.pow i).mul (hy.pow j)).mul ((hv.pow k).mul (hw.pow l))).mono ?_
    simpa only [mul_zero,add_zero,mul_add,add_assoc] using Nat.mul_le_mul_left m hn
  | succ r ih =>
    have hp := increment_bound ha hh hd (i:=i) (j:=j) (by omega) (by omega) (by omega)
      (ih (i:=i-1) (j:=j+1) (k:=k) (l:=l) (by omega))
      (ih (i:=i+2) (j:=j-1) (k:=k) (l:=l) (by omega))
      (ih (i:=i) (j:=j-1) (k:=k) (l:=l) (by omega))
    have hq := increment_bound ha hh hb (i:=k) (j:=l) (by omega) (by omega) (by omega)
      (ih (i:=i) (j:=j) (k:=k-1) (l:=l+1) (by omega))
      (ih (i:=i) (j:=j) (k:=k+2) (l:=l-1) (by omega))
      (ih (i:=i) (j:=j) (k:=k) (l:=l-1) (by omega))
    exact (hp.add hq).mono (by rw [mul_add]; omega)

end
end ZilberPink.Schneider
