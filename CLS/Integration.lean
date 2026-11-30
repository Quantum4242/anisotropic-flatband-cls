import CLS.Core
import CLS.Connectivity

open scoped BigOperators

namespace CLSRelease

/--
The integrated release theorem:
a 35-site compactly supported zero-energy eigenstate exists for a
Hermitian, odd-displacement, absolutely summable infinite-range hopping
kernel, and the support of that hopping kernel generates all of Z².
-/
theorem connected_35_site_counterexample :
    ∃ t : ℤ × ℤ → ℂ,
      Summable (fun x => ‖t x‖) ∧
      (¬ ∃ B : Finset (ℤ × ℤ), ∀ x, t x ≠ 0 → x ∈ B) ∧
      t ≠ 0 ∧
      (∀ x, x.1 % 2 = 0 → t x = 0) ∧
      (∀ x, star (t x) = t (-x)) ∧
      CLSAudit.EigenOnSupport CLS35.support35 t CLS35.V CLS35.ψ 0 ∧
      (∀ x, CLS35.ψ x ≠ 0 ↔ x ∈ CLS35.support35) ∧
      CLS35.support35.card = 35 ∧
      AddSubgroup.closure {x : ℤ × ℤ | t x ≠ 0} = ⊤ := by
  obtain ⟨t, htnz, hbound, hker, hparity, hhermitian, heigen, hsupport, hcard⟩ :=
    CLS35.physical_pointwise_counterexample

  have hsum : Summable (fun x : ℤ × ℤ => ‖t x‖) :=
    CLS35.denominator_summable t hbound hker

  have hinfinite :
      ¬ ∃ B : Finset (ℤ × ℤ), ∀ x, t x ≠ 0 → x ∈ B :=
    CLS35.denominator_infinite_support t hbound hker

  -- The two modules contain duplicate definitions of the same integer
  -- denominator tables. Record their definitional equality explicitly;
  -- do not unfold both tables independently inside `simp`.
  have hsites : CLS35.offSites = CLSConnectivity.offSites := rfl
  have hd0 : CLS35.d0 = CLSConnectivity.d0 := rfl
  have hdi : CLS35.di = CLSConnectivity.di := rfl
  have hni : CLS35.ni = CLSConnectivity.ni := rfl

  have hkerConn :
      ∀ x : ℤ × ℤ,
        (CLSConnectivity.d0 : ℂ) * t x +
          (∑ b ∈ CLSConnectivity.offSites,
            (CLSConnectivity.di b : ℂ) * t (x - b)) =
          (CLSConnectivity.ni x : ℂ) := by
    intro x
    have hcore :
        (CLS35.d0 : ℂ) * t x +
          (∑ b ∈ CLS35.offSites,
            (CLS35.di b : ℂ) * t (x - b)) =
          (CLS35.ni x : ℂ) := by
      simpa [CLSKernel.conv, CLS35.d, CLS35.n] using hker x
    simpa only [hsites, hd0, hdi, hni] using hcore

  have hconnected :
      AddSubgroup.closure {x : ℤ × ℤ | t x ≠ 0} = ⊤ :=
    CLSConnectivity.denominator_support_generates t hsum hkerConn

  exact ⟨t, hsum, hinfinite, htnz, hparity, hhermitian,
    heigen, hsupport, hcard, hconnected⟩

#print axioms CLSRelease.connected_35_site_counterexample

end CLSRelease
