<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# R31 source-first independent verification

Six new sources exactly matched author bytes and independently strict replayed on Lean 4.33.1, with -j1 and warningAsError. Each of the new target .olean files was compiled by a nonauthor reviewer rather than copied from the author. Prior source-matched independent dependency closures were reused (209 for normalized extrema, 212 for raw polynomial cluster, 199 plus two new independently checked modules for reflection; empirical actual uses the independently checked raw and normalized prerequisites). See the exact source hashes and endpoint logs. Generic Cesàro mean and cutoff transfer are independent of the quartic premise; actual wrappers apply to genuine raw and normalized sequences. The explicit uniform cutoff tail bounds are used with eventual positive slack, and the Lipschitz test error is exactly K times the tail. No assertion of normalized nonconvergence, sharp polynomial exponent, or full Haar pushforward formalization. Research assisted by AI; not human peer-reviewed.

b917cb34511d81867dd631e37db70709e12c823f29dcf3997e1ee8243467289b  QuarticNormalizedActualExtrema.lean
654fe9122d68de8210edf9a87980d29363ba33cf2ae5a66396ece828e1b49204  QuarticPolynomialClusterRate.lean
0caa2384ccc4a4c71e1671840494cabf9ddfcfaa68ff78df6185e74727e5779f  ActualQuarticNormalizedComplementTransfer.lean
51b7226a83e07535cf4c61a6807ffbe3ad0d5341d4fee4036bf4390f49b1a049  PeriodicallyApproximatedCesaro.lean
acea6605a4ef09842b4d3ba0a1a339d19120a7c85c3811d2dae13165f6ff68b0  GenericCesaroCutoffs.lean
00d6716eb40cf570e6a0bd8940c404d28a35f0d8e6b5038b305f70a333f832f4  QuarticEmpiricalActual.lean
